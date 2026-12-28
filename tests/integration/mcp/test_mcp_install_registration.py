"""One-click install registers the server's OAuth client. Every vendor host is a local fake reached through an
owned forward proxy, so no case can contact a real vendor."""

import base64
import hashlib
import json
import threading
import uuid
from collections.abc import Iterator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final
from urllib.parse import parse_qs, urlsplit

import httpx
import psycopg
import pytest
import yaml
from integration._support.client import Gateway, eventually, gateway_from_environment
from integration._support.database import read_rows, write_rows
from integration._support.forward_proxy import tunnelling_forward_proxy
from integration._support.mcp import ARTIFACTS_SERVER_ID, forget_mcp
from integration._support.process import OwnedState, owned_proxy
from integration._support.tls import server_context, write_self_signed_cert
from integration._support.wire import Reply, Request, wire_server

pytestmark: Final = pytest.mark.shares_worker_state

PUBLIC_URL: Final = "https://gateway.example"
CALLBACK: Final = f"{PUBLIC_URL}/callback"
INSTALL: Final = "/v1/mcp/server/install"
MIGRATIONS: Final = Path("litellm/proxy-extras/litellm_proxy_extras/migrations")
CATALOG_REVISION_TRIGGERS: Final = (
    "20260923000000_add_mcp_catalog_revision_trigger",
    "20261102000000_seed_mcp_catalog_revision",
)
CATALOG: Final = json.loads(Path("litellm/proxy/mcp_registry.json").read_text())["servers"]
VENDOR_URLS: Final = {preset["name"]: preset["url"] for preset in CATALOG if preset.get("url", "").startswith("https:")}
HOSTS: Final = tuple(sorted({urlsplit(url).hostname or "" for url in VENDOR_URLS.values()}))
SIDE_BY_SIDE: Final = (
    "notion",
    "linear",
    "sentry",
    "attio",
    "granola",
    "tavily",
    "airtable",
    "atlassian",
    "supabase",
    "datadog",
    "zapier",
    "clickup",
)


def _host(name: str) -> str:
    return urlsplit(VENDOR_URLS[name]).hostname or ""


@dataclass(frozen=True, slots=True)
class Held:
    arrived: threading.Event = field(default_factory=threading.Event)
    release: threading.Event = field(default_factory=threading.Event)


@dataclass(slots=True)
class Vendors:
    """Every catalog vendor at once: one behaviour per host, and every registration request kept."""

    behaviours: dict[str, str] = field(default_factory=dict)
    registrations: list[tuple[str, dict[str, object]]] = field(default_factory=list)
    issued: list[str] = field(default_factory=list)
    holds: list[Held] = field(default_factory=list)
    secrets: dict[tuple[str, str], str | None] = field(default_factory=dict)
    exchanges: list[tuple[str, str]] = field(default_factory=list)
    together: int = 0
    arrived_together: int = 0
    peak: int = 0
    everyone: threading.Event = field(default_factory=threading.Event)
    lock: threading.Lock = field(default_factory=threading.Lock)

    def reset(self) -> None:
        for held in self.holds:
            held.release.set()
        self.behaviours.clear()
        self.registrations.clear()
        self.issued.clear()
        self.holds.clear()
        self.secrets.clear()
        self.exchanges.clear()
        self.together = self.arrived_together = self.peak = 0
        self.everyone = threading.Event()

    def behave(self, name: str, behaviour: str) -> None:
        self.behaviours[_host(name)] = behaviour

    def answer_only_once_all_arrived(self, expected: int) -> None:
        self.together = expected

    def hold_next(self) -> Held:
        held: Final = Held()
        self.holds.append(held)
        return held

    def knows(self, name: str, client_id: str, secret: str | None) -> None:
        """A client the admin made at the vendor themselves."""
        self.secrets[(_host(name), client_id)] = secret

    def asked(self) -> tuple[str, ...]:
        return tuple(sorted(host for host, _ in self.registrations))

    def respond(self, request: Request) -> Reply:
        host: Final = request.headers.get("host", "").split(":")[0]
        path: Final = urlsplit(request.target).path
        behaviour: Final = self.behaviours.get(host, "ok")
        issuer: Final = f"https://{host}"
        if behaviour == "down":
            return Reply(status=503)
        if behaviour == "undiscoverable":
            return Reply(status=404)
        if path.startswith("/.well-known/oauth-protected-resource"):
            resource: Final = next(url for url in VENDOR_URLS.values() if urlsplit(url).hostname == host)
            return _json(200, {"resource": resource, "authorization_servers": [issuer]})
        if path.startswith("/.well-known/"):
            registration: Final = (
                {} if behaviour in ("no_registration", "cimd") else {"registration_endpoint": f"{issuer}/register"}
            )
            cimd: Final = {"client_id_metadata_document_supported": True} if behaviour in ("cimd", "cimd_too") else {}
            return _json(
                200,
                {
                    "issuer": issuer,
                    "authorization_endpoint": f"{issuer}/authorize",
                    "token_endpoint": f"{issuer}/token",
                    "response_types_supported": ["code"],
                    "code_challenge_methods_supported": ["S256"],
                    "token_endpoint_auth_methods_supported": ["none"],
                    **registration,
                    **cimd,
                },
            )
        if path == "/token" and request.method == "POST":
            return self._exchange(host, request)
        if path == "/register" and request.method == "POST":
            return self._register(host, behaviour, json.loads(request.body))
        metadata: Final = f'resource_metadata="{issuer}/.well-known/oauth-protected-resource"'
        challenge: Final = " ".join(("Bearer", metadata))
        return Reply(status=401, headers={"www-authenticate": challenge})

    def _register(self, host: str, behaviour: str, asked: dict[str, object]) -> Reply:
        with self.lock:
            self.registrations.append((host, asked))
            held: Final = self.holds.pop(0) if self.holds else None
            self.arrived_together += 1
            self.peak = max(self.peak, self.arrived_together)
            if self.arrived_together == self.together:
                self.everyone.set()
        if self.together:
            self.everyone.wait(10)
        if held is not None:
            held.arrived.set()
            held.release.wait(40)
        with self.lock:
            self.arrived_together -= 1
        if behaviour == "refuses":
            return _json(400, {"error": "invalid_client_metadata", "error_description": "redirect not allowed"})
        if behaviour == "forbids":
            return Reply(status=403, body=b"<html>vendor-private-page</html>", content_type="text/html")
        if behaviour == "broken":
            return _json(500, {"detail": "vendor-private-page"})
        if behaviour == "reset":
            return Reply(drop_connection=True)
        if behaviour == "no_client_id":
            return _json(201, {"redirect_uris": asked["redirect_uris"]})
        with self.lock:
            client_id: Final = f"dcr-{uuid.uuid4().hex[:12]}"
            self.issued.append(client_id)
        secret: Final = "vendor-made" if behaviour == "confidential" else None
        self.secrets[(host, client_id)] = secret
        confidential: Final = {"client_secret": secret, "token_endpoint_auth_method": "client_secret_basic"}
        return _json(
            201,
            {
                "client_id": client_id,
                "redirect_uris": asked["redirect_uris"],
                "token_endpoint_auth_method": "none",
                **(confidential if secret else {}),
            },
        )

    def _exchange(self, host: str, request: Request) -> Reply:
        """200 only for a known client that proves itself the way that client has to."""
        form: Final = {name: values[0] for name, values in parse_qs(request.body.decode()).items()}
        scheme, _, encoded = request.headers.get("authorization", "").partition(" ")
        basic: Final = base64.b64decode(encoded).decode().partition(":") if scheme.lower() == "basic" else None
        client_id: Final = basic[0] if basic else form.get("client_id", "")
        secret: Final = basic[2] if basic else form.get("client_secret", "")
        self.exchanges.append((client_id, secret))
        known: Final = (host, client_id) in self.secrets and (self.secrets[(host, client_id)] or "") == secret
        if not known:
            return _json(401, {"error": "invalid_client"})
        return _json(200, {"access_token": uuid.uuid4().hex, "token_type": "Bearer", "expires_in": 3600})


def _json(status: int, body: Mapping[str, object]) -> Reply:
    return Reply(status=status, body=json.dumps(body).encode())


@dataclass(frozen=True, slots=True)
class Rig:
    vendors: Vendors
    environment: Mapping[str, str]
    config: Path
    shared: Gateway


@pytest.fixture(scope="module")
def rig(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Rig]:
    directory: Final = tmp_path_factory.mktemp("mcp-install-registration")
    certificate, key = write_self_signed_cert(directory, HOSTS)
    shipped: Final = yaml.safe_load(Path("tests/integration/proxy_config.yaml").read_text())
    config: Final = directory / "config.yaml"
    settings: Final = {**shipped.get("litellm_settings", {}), "user_url_validation": False}
    config.write_text(yaml.safe_dump({**shipped, "litellm_settings": settings}))
    vendors: Final = Vendors()
    with (
        wire_server(vendors.respond, tls=server_context(certificate, key)) as wire,
        tunnelling_forward_proxy(int(wire.url.rsplit(":", 1)[1])) as tunnel,
        gateway_from_environment() as shared,
    ):
        environment: Final = {
            "HTTPS_PROXY": tunnel.url,
            "HTTP_PROXY": tunnel.url,
            "NO_PROXY": "127.0.0.1,localhost",
            "SSL_CERT_FILE": str(certificate),
        }
        yield Rig(vendors, environment, config, shared)


@contextmanager
def _booted(
    rig: Rig, directory: Path, public_url: str | None, config: Path | None = None, state: OwnedState | None = None
) -> Iterator[Gateway]:
    with owned_proxy(
        rig.shared,
        directory,
        {**rig.environment, **({} if public_url is None else {"PROXY_BASE_URL": public_url})},
        config=config or rig.config,
        remove_environment=("PROXY_BASE_URL",) if public_url is None else (),
        state=state,
    ) as proxy:
        yield proxy


@pytest.fixture(scope="module")
def proxy(rig: Rig, tmp_path_factory: pytest.TempPathFactory) -> Iterator[Gateway]:
    with _booted(rig, tmp_path_factory.mktemp("mcp-install-proxy"), PUBLIC_URL) as booted:
        yield booted


@pytest.fixture(autouse=True)
def _clean(rig: Rig, proxy: Gateway) -> Iterator[None]:
    rig.vendors.reset()
    yield
    rig.vendors.reset()
    for server in _listed(proxy).values():
        if server["server_id"] != ARTIFACTS_SERVER_ID:
            forget_mcp(proxy, str(server["server_id"]))


def _call(gateway: Gateway, method: str, path: str, body: object = None, key: str | None = None) -> httpx.Response:
    return gateway.client.request(
        method, path, json=body, headers={"x-litellm-api-key": key or gateway.key}, timeout=60
    )


def _install(gateway: Gateway, *names: str, **fields: object) -> dict[str, list[dict[str, str]]]:
    response: Final = _call(gateway, "POST", INSTALL, {"servers": list(names), **fields})
    assert response.status_code == 200, response.text
    return response.json()


def _listed(gateway: Gateway, key: str | None = None) -> dict[str, dict[str, object]]:
    response: Final = _call(gateway, "GET", "/v1/mcp/server", key=key)
    assert response.status_code == 200, response.text
    return {server["server_name"]: server for server in response.json()}


def _id(gateway: Gateway, name: str) -> str:
    return str(_listed(gateway)[name]["server_id"])


def _stored(name: str, database_url: str | None = None) -> dict[str, object]:
    rows: Final = read_rows(
        'SELECT server_id, issuer, credentials, description FROM "LiteLLM_MCPServerTable" WHERE alias = %s',
        (name,),
        database_url=database_url,
    )
    assert len(rows) == 1, rows
    return rows[0]


def _client(name: str) -> object:
    return (_stored(name)["credentials"] or {}).get("client_id")


def _authorize(gateway: Gateway, server_id: str, key: str | None = None) -> httpx.Response:
    challenge: Final = base64.urlsafe_b64encode(hashlib.sha256(b"v" * 64).digest()).rstrip(b"=").decode()
    return gateway.client.get(
        f"/v1/mcp/server/oauth/{server_id}/authorize",
        params={
            "redirect_uri": "http://127.0.0.1:3999/callback",
            "state": "s1",
            "code_challenge": challenge,
            "code_challenge_method": "S256",
            "response_type": "code",
        },
        headers={"Authorization": f"Bearer {key or gateway.key}"},
        follow_redirects=False,
        timeout=30,
    )


def _sent_to_the_vendor(response: httpx.Response) -> dict[str, str]:
    assert response.status_code == 307, response.text
    location: Final = urlsplit(response.headers["location"])
    query: Final = {name: values[0] for name, values in parse_qs(location.query).items()}
    return {**query, "endpoint": f"{location.scheme}://{location.netloc}{location.path}"}


def _register(gateway: Gateway, server_id: str, key: str | None = None) -> httpx.Response:
    return _call(gateway, "POST", f"/v1/mcp/server/oauth/{server_id}/register", {"client_name": "app"}, key)


def _reasons(body: Mapping[str, Sequence[Mapping[str, str]]]) -> dict[str, str]:
    return {entry["name"]: entry["error"] for entry in body["unregistered"]}


def _named_unregistered(body: Mapping[str, object]) -> object:
    """For what main does too, where the field does not exist. The tests of new behavior read it directly."""
    return body.get("unregistered", [])


def _awaits(gateway: Gateway, name: str, key: str | None = None) -> object:
    return _listed(gateway, key)[name].get("awaits_client_registration")


def test_install_saves_the_vendors_client(rig: Rig, proxy: Gateway) -> None:
    body: Final = _install(proxy, "notion")

    assert ([entry["name"] for entry in body["imported"]], body["unregistered"]) == (["notion"], [])
    assert rig.vendors.registrations == [
        (
            _host("notion"),
            {
                "client_name": "LiteLLM Proxy",
                "redirect_uris": [CALLBACK],
                "grant_types": ["authorization_code", "refresh_token"],
                "response_types": ["code"],
                "token_endpoint_auth_method": "none",
            },
        )
    ]
    assert _stored("notion")["credentials"]["redirect_uris"] == [CALLBACK]
    sent: Final = _sent_to_the_vendor(_authorize(proxy, _id(proxy, "notion")))
    assert sent["endpoint"] == f"https://{_host('notion')}/authorize"
    assert (sent["client_id"], sent["redirect_uri"]) == (rig.vendors.issued[0], CALLBACK)
    assert _awaits(proxy, "notion") is None


def test_only_self_registering_servers_call_the_vendor(rig: Rig, proxy: Gateway) -> None:
    body: Final = _install(proxy, "github", "gmail", "deepwiki")

    assert len(body["imported"]) == 3
    assert _named_unregistered(body) == []
    assert rig.vendors.registrations == []


@pytest.mark.parametrize(
    ("name", "behaviour", "reason"),
    [
        ("notion", "refuses", "redirect not allowed"),
        ("linear", "broken", "500"),
        ("sentry", "reset", "Could not register with the vendor"),
        ("attio", "no_client_id", "could not be saved"),
        ("granola", "no_registration", "did not give LiteLLM an OAuth client"),
        ("tavily", "forbids", "403"),
        ("notion", "down", "discovery"),
    ],
)
def test_a_vendor_that_gives_no_client_is_reported(
    rig: Rig, proxy: Gateway, name: str, behaviour: str, reason: str
) -> None:
    rig.vendors.behave(name, behaviour)

    body: Final = _install(proxy, name)

    assert [entry["name"] for entry in body["imported"]] == [name]
    assert body["errors"] == []
    assert reason in _reasons(body)[name]
    assert "vendor-private-page" not in json.dumps(body)
    assert _client(name) is None


@pytest.mark.parametrize("saved_meanwhile", [False, True])
def test_a_slow_vendor_is_cut_off(rig: Rig, proxy: Gateway, saved_meanwhile: bool) -> None:
    held: Final = rig.vendors.hold_next()

    with ThreadPoolExecutor(1) as pool:
        installing: Final = pool.submit(_install, proxy, "notion")
        assert held.arrived.wait(30), "install never reached the vendor"
        if saved_meanwhile:
            assert _register(proxy, _id(proxy, "notion")).status_code == 200
        body: Final = installing.result(timeout=60)
        still_held: Final = not held.release.is_set()
        held.release.set()

    assert still_held
    assert [entry["name"] for entry in body["imported"]] == ["notion"]
    if saved_meanwhile:
        assert body["unregistered"] == []
        assert _client("notion")
    else:
        assert "too long" in _reasons(body)["notion"]


@pytest.mark.parametrize("public_url", [None, "gateway.example"])
def test_without_a_public_url_nothing_is_registered(rig: Rig, tmp_path: Path, public_url: str | None) -> None:
    with _booted(rig, tmp_path, public_url) as bare:
        body: Final = _install(bare, "notion")
        awaiting: Final = _awaits(bare, "notion")

    assert [entry["name"] for entry in body["imported"]] == ["notion"]
    assert "PROXY_BASE_URL" in _reasons(body)["notion"]
    assert rig.vendors.registrations == []
    assert awaiting is None


def test_one_vendor_never_affects_another(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("linear", "broken")
    rig.vendors.answer_only_once_all_arrived(len(SIDE_BY_SIDE))

    body: Final = _install(proxy, *SIDE_BY_SIDE)

    assert [entry["name"] for entry in body["imported"]] == list(SIDE_BY_SIDE)
    assert list(_reasons(body)) == ["linear"]
    assert rig.vendors.peak == len(SIDE_BY_SIDE)
    assert [name for name in SIDE_BY_SIDE if not _client(name)] == ["linear"]


def test_skipped_servers_are_left_alone(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("linear", "broken")
    _install(proxy, "linear")
    before: Final = rig.vendors.asked()

    body: Final = _install(proxy, "linear", "no_such_server", "postgresql")

    assert (body["imported"], _named_unregistered(body)) == ([], [])
    assert rig.vendors.asked() == before


@pytest.mark.parametrize("first_to_save", ["user", "install"])
def test_overlapping_registrations_store_one_client(rig: Rig, proxy: Gateway, first_to_save: str) -> None:
    held_install: Final = rig.vendors.hold_next()
    held_user: Final = rig.vendors.hold_next() if first_to_save == "install" else None

    with proxy.scenario() as scenario, ThreadPoolExecutor(2) as pool:
        key: Final = scenario.key(user_id=scenario.user(user_role="internal_user"))
        installing: Final = pool.submit(_install, proxy, "notion", allow_all_keys=True)
        assert held_install.arrived.wait(30), "install never reached the vendor"
        server_id: Final = _id(proxy, "notion")
        registering: Final = pool.submit(_register, proxy, server_id, key)
        if held_user is None:
            assert registering.result(timeout=30).status_code == 200
            held_install.release.set()
            body: Final = installing.result(timeout=30)
        else:
            assert held_user.arrived.wait(30), "the user's register never reached the vendor"
            held_install.release.set()
            body = installing.result(timeout=30)
            held_user.release.set()
            assert registering.result(timeout=30).status_code == 200

        assert body["unregistered"] == []
        assert len(rig.vendors.issued) == 2
        kept: Final = rig.vendors.issued[0]
        assert _sent_to_the_vendor(_authorize(proxy, server_id))["client_id"] == kept
        assert _sent_to_the_vendor(_authorize(proxy, server_id, key))["client_id"] == kept


def test_import_is_unchanged(rig: Rig, proxy: Gateway) -> None:
    response: Final = _call(
        proxy, "POST", "/v1/mcp/server/import", {"mcpServers": {"notion": {"url": VENDOR_URLS["notion"]}}}
    )

    assert response.status_code == 200, response.text
    assert sorted(response.json()) == ["errors", "imported", "skipped"]
    assert [entry["name"] for entry in response.json()["imported"]] == ["notion"]
    assert rig.vendors.registrations == []


def test_a_vendor_that_reads_our_metadata_needs_nothing(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("notion", "cimd")

    body: Final = _install(proxy, "notion")

    assert _named_unregistered(body) == []
    assert rig.vendors.registrations == []
    assert _awaits(proxy, "notion") is None


@pytest.fixture
def revisioned(rig: Rig, tmp_path: Path) -> Iterator[Gateway]:
    """A proxy on its own database, with the catalog revision triggers real databases have."""
    with _booted(rig, tmp_path, PUBLIC_URL, state=OwnedState.PRIVATE) as fresh:
        assert fresh.database_url is not None
        with psycopg.connect(fresh.database_url, autocommit=True) as database:
            for migration in CATALOG_REVISION_TRIGGERS:
                database.execute((MIGRATIONS / migration / "migration.sql").read_bytes())
        yield fresh


def test_the_next_list_sees_what_discovery_found(rig: Rig, revisioned: Gateway) -> None:
    rig.vendors.behave("notion", "cimd")

    assert _named_unregistered(_install(revisioned, "notion")) == []

    assert _awaits(revisioned, "notion") is None


def _move(gateway: Gateway, server_id: str, url: str, **fields: object) -> None:
    saved: Final = _call(gateway, "PUT", "/v1/mcp/server", {"server_id": server_id, "url": url, **fields})
    assert saved.status_code == 202, saved.text


@pytest.mark.parametrize("app_registers_first", [False, True], ids=["authorize_only", "registers_first"])
def test_a_moved_server_signs_in_at_its_new_vendor(rig: Rig, revisioned: Gateway, app_registers_first: bool) -> None:
    _install(revisioned, "notion", allow_all_keys=True)
    server_id: Final = _id(revisioned, "notion")

    _move(revisioned, server_id, VENDOR_URLS["sentry"])

    with revisioned.scenario() as scenario:
        app: Final = scenario.key(user_id=scenario.user(user_role="internal_user"))
        if app_registers_first:
            assert _register(revisioned, server_id, app).status_code == 200
        sent: Final = _sent_to_the_vendor(_authorize(revisioned, server_id, app))
    assert [host for host, _ in rig.vendors.registrations] == [_host("notion"), _host("sentry")]
    assert rig.vendors.registrations[1][1] == rig.vendors.registrations[0][1]
    assert (sent["endpoint"], sent["client_id"]) == (f"https://{_host('sentry')}/authorize", rig.vendors.issued[1])


def test_a_move_on_the_same_issuer_keeps_the_client(rig: Rig, revisioned: Gateway) -> None:
    _install(revisioned, "notion")
    server_id: Final = _id(revisioned, "notion")

    _move(revisioned, server_id, f"https://{_host('notion')}/sse")

    assert _sent_to_the_vendor(_authorize(revisioned, server_id))["client_id"] == rig.vendors.issued[0]
    assert len(rig.vendors.registrations) == 1


def test_a_move_to_a_vendor_that_is_down_is_still_saved(rig: Rig, revisioned: Gateway) -> None:
    _install(revisioned, "notion")
    before: Final = _stored("notion", revisioned.database_url)["credentials"]["client_id"]
    rig.vendors.behave("sentry", "down")

    _move(revisioned, _id(revisioned, "notion"), VENDOR_URLS["sentry"])

    assert _stored("notion", revisioned.database_url)["credentials"]["client_id"] == before
    assert rig.vendors.asked() == (_host("notion"),)


def _with_a_client_from_the_edit_form(gateway: Gateway) -> str:
    """Its alias. A client entered in the edit form records the discovered issuer, which is written here."""
    alias: Final = _add_by_hand(gateway, VENDOR_URLS["notion"], credentials={"client_id": "customer-app"})
    write_rows(
        'UPDATE "LiteLLM_MCPServerTable" SET credentials = '
        "jsonb_set(credentials, '{dcr_issuer}', to_jsonb(%s::text)) WHERE alias = %s",
        (f"https://{_host('notion')}", alias),
        database_url=gateway.database_url,
    )
    return alias


@pytest.mark.parametrize("given", ["earlier", "in_the_same_save"])
def test_a_move_leaves_an_admins_own_client(rig: Rig, revisioned: Gateway, given: str) -> None:
    alias: Final = (
        _with_a_client_from_the_edit_form(revisioned)
        if given == "earlier"
        else _server_with_a_client(revisioned, records_issuer=True)
    )
    before: Final = _stored(alias, revisioned.database_url)["credentials"]
    asked: Final = rig.vendors.asked()
    sent: Final = {} if given == "earlier" else {"credentials": {"client_id": rig.vendors.issued[0]}}

    _move(revisioned, _id(revisioned, alias), VENDOR_URLS["sentry"], **sent)

    assert rig.vendors.asked() == asked
    assert before["dcr_issuer"] == f"https://{_host('notion')}"
    assert _stored(alias, revisioned.database_url)["credentials"]["dcr_issuer"] == before["dcr_issuer"]


def test_a_save_that_keeps_the_url_calls_no_vendor(rig: Rig, revisioned: Gateway) -> None:
    _install(revisioned, "notion")
    write_rows(  # a gateway that changed its public URL: any registration attempt would now reach the vendor
        'UPDATE "LiteLLM_MCPServerTable" SET credentials = '
        "jsonb_set(credentials, '{redirect_uris}', '[\"https://old.example/callback\"]') WHERE alias = %s",
        ("notion",),
        database_url=revisioned.database_url,
    )

    saved: Final = _call(
        revisioned, "PUT", "/v1/mcp/server", {"server_id": _id(revisioned, "notion"), "description": "edited"}
    )

    assert saved.status_code == 202, saved.text
    assert len(rig.vendors.registrations) == 1


@contextmanager
def _worker_without_discovery(rig: Rig, directory: Path, name: str, **environment: object) -> Iterator[Gateway]:
    """A second worker that booted while the vendor was unreachable. It stays unreachable until the block ends,
    so the worker cannot discover on its own, unless the test brings the vendor back."""
    before: Final = rig.vendors.behaviours.get(_host(name), "ok")
    rig.vendors.behave(name, "undiscoverable")
    with _booted(rig, directory, PUBLIC_URL, **environment) as fresh:
        assert _listed(fresh)[name].get("issuer") is None
        yield fresh
    rig.vendors.behave(name, before)


def _preferring_our_metadata(rig: Rig, directory: Path) -> Path:
    config: Final = directory / "prefers-cimd.yaml"
    shipped: Final = yaml.safe_load(rig.config.read_text())
    settings: Final = {**shipped.get("general_settings", {}), "mcp_prefer_client_id_metadata_document": True}
    config.write_text(yaml.safe_dump({**shipped, "general_settings": settings}))
    return config


@pytest.mark.parametrize("worker", ["discovered", "undiscovered"])
def test_a_vendor_we_identify_ourselves_to_is_not_left_waiting(
    rig: Rig, proxy: Gateway, tmp_path: Path, worker: str
) -> None:
    rig.vendors.behave("notion", "cimd_too")
    config: Final = _preferring_our_metadata(rig, tmp_path)
    with _booted(rig, tmp_path, PUBLIC_URL, config) as installer:
        assert _named_unregistered(_install(installer, "notion")) == []
        server_id: Final = _id(installer, "notion")
        with (
            _worker_without_discovery(rig, tmp_path, "notion", config=config)
            if worker == "undiscovered"
            else nullcontext(installer)
        ) as asked:
            if worker == "discovered":
                assert eventually(lambda: _awaits(asked, "notion"), lambda value: value is None) is None
            rig.vendors.behave("notion", "cimd_too")
            registered: Final = _register(asked, server_id)
            assert registered.status_code == 200, registered.text
            assert registered.json()["client_id"].startswith(PUBLIC_URL)
            assert _awaits(asked, "notion") is None
    assert rig.vendors.registrations == []


@pytest.mark.parametrize("failure", ["down", "saved_after_discovery", "saved_before_discovery"])
def test_the_list_names_servers_still_waiting(rig: Rig, proxy: Gateway, tmp_path: Path, failure: str) -> None:
    rig.vendors.behave("attio", "down" if failure == "down" else "refuses")
    _install(proxy, "attio")
    server_id: Final = _id(proxy, "attio")

    with (
        _worker_without_discovery(rig, tmp_path, "attio") if failure == "saved_before_discovery" else nullcontext(proxy)
    ) as worker:
        if failure != "down":
            listed: Final = eventually(lambda: _listed(proxy)["attio"], lambda server: bool(server.get("issuer")))
            _save_as_listed(worker, listed, description="edited")
            assert _stored("attio")["issuer"] == listed["issuer"]

        assert _awaits(worker, "attio") is True
        one: Final = _call(worker, "GET", f"/v1/mcp/server/{server_id}")
        assert one.json()["awaits_client_registration"] is True

        rig.vendors.behave("attio", "ok")
        assert _register(worker, server_id).status_code == 200
        assert eventually(lambda: _awaits(worker, "attio"), lambda value: value is None) is None
        assert _sent_to_the_vendor(_authorize(worker, server_id))["client_id"] == rig.vendors.issued[0]


def _add_by_hand(gateway: Gateway, url: str, **fields: object) -> str:
    alias: Final = "hand" + uuid.uuid4().hex[:8]
    created: Final = _call(
        gateway,
        "POST",
        "/v1/mcp/server",
        {
            "server_name": alias,
            "alias": alias,
            "url": url,
            "transport": "http",
            "auth_type": "oauth2",
            "oauth2_flow": "authorization_code",
            "allow_all_keys": True,
            **fields,
        },
    )
    assert created.status_code == 201, created.text
    return alias


def test_only_admins_see_it_and_only_when_true(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("attio", "broken")
    _install(proxy, "attio", "notion", allow_all_keys=True)
    own_server: Final = _add_by_hand(
        proxy,
        VENDOR_URLS["linear"],
        authorization_url="https://sso.example/authorize",
        token_url="https://sso.example/token",
    )
    elsewhere: Final = _add_by_hand(proxy, f"https://{_host('sentry')}/another-path")

    own_issuer: Final = _add_by_hand(proxy, VENDOR_URLS["granola"], issuer="https://sso.example")

    admin: Final = {name: _awaits(proxy, name) for name in ("attio", "notion", own_server, own_issuer, elsewhere)}
    assert admin == {"attio": True, "notion": None, own_server: None, own_issuer: True, elsewhere: None}
    with proxy.scenario() as scenario:
        user: Final = scenario.key(user_id=scenario.user(user_role="internal_user"))
        restricted: Final = scenario.key(allowed_routes=["/v1/mcp/server"])
        assert _awaits(proxy, "attio", user) is None
        assert _awaits(proxy, "attio", restricted) is None


def test_an_admins_own_client_is_never_replaced(rig: Rig, proxy: Gateway) -> None:
    alias: Final = _add_by_hand(proxy, VENDOR_URLS["notion"], credentials={"client_id": "customer-app"})
    server_id: Final = _id(proxy, alias)

    assert _register(proxy, server_id).status_code == 200
    body: Final = _install(proxy, "notion")

    assert (body["imported"], _named_unregistered(body)) == ([], [])
    assert rig.vendors.registrations == []
    assert _sent_to_the_vendor(_authorize(proxy, server_id))["client_id"] == "customer-app"


def _save_as_listed(gateway: Gateway, listed: Mapping[str, object], **changes: object) -> None:
    kept: Final = {name: value for name, value in listed.items() if value is not None}
    sent: Final = {**kept, **changes}
    saved: Final = _call(gateway, "PUT", "/v1/mcp/server", sent)
    assert saved.status_code == 202, saved.text


def _server_with_a_client(gateway: Gateway, records_issuer: bool) -> str:
    """Its alias. A client the gateway registered records its issuer; one typed by hand records none.

    Registers the way the dashboard's Connect does, so main gets the client too."""
    if not records_issuer:
        return _add_by_hand(gateway, VENDOR_URLS["notion"], credentials={"client_id": "customer-app"})
    _install(gateway, "notion")
    assert _register(gateway, _id(gateway, "notion")).status_code == 200
    return "notion"


@pytest.mark.parametrize("worker", ["discovered", "undiscovered"])
def test_saving_the_server_again_keeps_its_client(rig: Rig, proxy: Gateway, tmp_path: Path, worker: str) -> None:
    _server_with_a_client(proxy, records_issuer=True)
    listed: Final = eventually(lambda: _listed(proxy)["notion"], lambda server: bool(server.get("issuer")))
    client: Final = _client("notion")
    assert client and _stored("notion")["issuer"] is None

    if worker == "discovered":
        _save_as_listed(proxy, listed, description="edited")
    else:
        with _worker_without_discovery(rig, tmp_path, "notion") as fresh:
            _save_as_listed(fresh, listed, description="edited")

    stored: Final = _stored("notion")
    assert (stored["description"], stored["credentials"].get("client_id")) == ("edited", client)
    assert stored["issuer"] == listed["issuer"]
    sent: Final = _sent_to_the_vendor(_authorize(proxy, str(listed["server_id"])))
    assert sent["client_id"] == rig.vendors.issued[0]


@dataclass(frozen=True, slots=True)
class Save:
    """One save that must end as main ends it: what the row held before, and what the admin sends."""

    records_issuer: bool
    sent: Mapping[str, object]
    keeps: str | None
    worker_has_discovered: bool = True


@pytest.mark.parametrize(
    "save",
    [
        Save(True, {"issuer": "https://sso.example"}, None),
        Save(False, {"issuer": f"https://{_host('notion')}"}, None),
        Save(True, {}, "registered", worker_has_discovered=False),
        Save(True, {"issuer": None}, "registered", worker_has_discovered=False),
        Save(True, {"issuer": ""}, "registered", worker_has_discovered=False),
        Save(True, {"credentials": {"client_id": "own-app"}}, "own-app", worker_has_discovered=False),
    ],
    ids=["another_issuer", "no_record", "no_issuer", "null_issuer", "empty_issuer", "own_client"],
)
def test_a_save_drops_the_client_only_for_a_changed_issuer(
    rig: Rig, proxy: Gateway, tmp_path: Path, save: Save
) -> None:
    alias: Final = _server_with_a_client(proxy, save.records_issuer)
    assert _client(alias)
    assert bool(_stored(alias)["credentials"].get("dcr_issuer")) is save.records_issuer
    server_id: Final = _id(proxy, alias)

    with (
        nullcontext(proxy)
        if save.worker_has_discovered
        else _worker_without_discovery(rig, tmp_path, "notion") as worker
    ):
        _save_as_listed(worker, _listed(worker)[alias], **save.sent)

    if save.keeps is None:
        assert _client(alias) is None
    else:
        kept: Final = rig.vendors.issued[0] if save.keeps == "registered" else save.keeps
        assert _sent_to_the_vendor(_authorize(proxy, server_id))["client_id"] == kept
    if save.keeps == "own-app":
        assert _stored(alias)["credentials"].get("dcr_issuer") is None


def _token_exchange(gateway: Gateway, alias: str) -> httpx.Response:
    """One app's whole sign-in: authorize, the vendor sending the browser back, then the code for a token."""
    verifier: Final = "v" * 64
    challenge: Final = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
    app: Final = "http://127.0.0.1:3999/callback"
    with httpx.Client(base_url=str(gateway.client.base_url), timeout=60, trust_env=False) as browser:
        authorize: Final = browser.get(
            f"/{alias}/authorize",
            params={
                "redirect_uri": app,
                "state": "s1",
                "code_challenge": challenge,
                "code_challenge_method": "S256",
                "response_type": "code",
            },
        )
        state: Final = _sent_to_the_vendor(authorize)["state"]
        cookie: Final = "; ".join(f"{name}={value}" for name, value in authorize.cookies.items())
        back: Final = browser.get("/callback", params={"code": "c1", "state": state}, headers={"cookie": cookie})
        assert back.is_redirect, back.text
        return browser.post(
            f"/{alias}/token",
            data={
                "grant_type": "authorization_code",
                "code": parse_qs(urlsplit(back.headers["location"]).query)["code"][0],
                "redirect_uri": app,
                "client_id": "app",
                "code_verifier": verifier,
            },
            headers={"cookie": cookie, "x-litellm-api-key": gateway.key},
        )


@pytest.mark.parametrize("secret", [None, "my-secret"], ids=["public", "with_secret"])
def test_an_admins_own_client_replaces_the_registered_one(rig: Rig, proxy: Gateway, secret: str | None) -> None:
    rig.vendors.behave("notion", "confidential")
    _server_with_a_client(proxy, records_issuer=True)
    rig.vendors.knows("notion", "own-app", secret)
    own: Final = {"client_id": "own-app", **({} if secret is None else {"client_secret": secret})}

    saved: Final = _call(proxy, "PUT", "/v1/mcp/server", {"server_id": _id(proxy, "notion"), "credentials": own})
    assert saved.status_code == 202, saved.text

    exchanged: Final = _token_exchange(proxy, "notion")
    assert exchanged.status_code == 200, exchanged.text
    assert rig.vendors.exchanges == [("own-app", secret or "")]
    assert "redirect_uris" not in _stored("notion")["credentials"]


@pytest.mark.parametrize("edited", ["client_id", "scopes"])
def test_edits_that_keep_the_registered_client_keep_its_secret(rig: Rig, proxy: Gateway, edited: str) -> None:
    rig.vendors.behave("notion", "confidential")
    _server_with_a_client(proxy, records_issuer=True)
    client_id: Final = rig.vendors.issued[0]
    sent: Final = {"client_id": client_id} if edited == "client_id" else {"scopes": ["read"]}

    saved: Final = _call(proxy, "PUT", "/v1/mcp/server", {"server_id": _id(proxy, "notion"), "credentials": sent})
    assert saved.status_code == 202, saved.text

    exchanged: Final = _token_exchange(proxy, "notion")
    assert exchanged.status_code == 200, exchanged.text
    assert rig.vendors.exchanges == [(client_id, "vendor-made")]


def test_clearing_a_typed_issuer_is_still_a_change(rig: Rig, proxy: Gateway) -> None:
    alias: Final = _add_by_hand(
        proxy, VENDOR_URLS["notion"], issuer=f"https://{_host('notion')}", credentials={"client_id": "customer-app"}
    )
    write_rows(  # rows saved before clients recorded their issuer look like this
        'UPDATE "LiteLLM_MCPServerTable" SET credentials = credentials - %s WHERE alias = %s', ("dcr_issuer", alias)
    )
    assert _stored(alias)["issuer"] and _client(alias) and "dcr_issuer" not in _stored(alias)["credentials"]

    saved: Final = _call(proxy, "PUT", "/v1/mcp/server", {"server_id": _id(proxy, alias), "issuer": None})
    assert saved.status_code == 202, saved.text

    assert _client(alias) is None


def test_changing_an_admins_client_id_merges_as_before(rig: Rig, proxy: Gateway) -> None:
    alias: Final = _add_by_hand(
        proxy, VENDOR_URLS["notion"], credentials={"client_id": "first-app", "client_secret": "kept-secret"}
    )
    rig.vendors.knows("notion", "second-app", "kept-secret")

    saved: Final = _call(
        proxy, "PUT", "/v1/mcp/server", {"server_id": _id(proxy, alias), "credentials": {"client_id": "second-app"}}
    )
    assert saved.status_code == 202, saved.text

    exchanged: Final = _token_exchange(proxy, alias)
    assert exchanged.status_code == 200, exchanged.text
    assert rig.vendors.exchanges == [("second-app", "kept-secret")]


def test_a_vendor_back_after_the_install_is_asked_again_at_once(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("notion", "down")
    assert list(_reasons(_install(proxy, "notion", allow_all_keys=True))) == ["notion"]
    rig.vendors.behave("notion", "ok")
    server_id: Final = _id(proxy, "notion")

    with proxy.scenario() as scenario:
        key: Final = scenario.key(user_id=scenario.user(user_role="internal_user"))
        registered: Final = _register(proxy, server_id, key)
        assert registered.status_code == 200, registered.text
        assert _sent_to_the_vendor(_authorize(proxy, server_id, key))["client_id"] == rig.vendors.issued[0]


def test_only_an_admin_asks_a_failing_vendor_again_at_once(rig: Rig, proxy: Gateway) -> None:
    rig.vendors.behave("notion", "down")
    _install(proxy, "notion", allow_all_keys=True)
    server_id: Final = _id(proxy, "notion")

    with proxy.scenario() as scenario:
        key: Final = scenario.key(user_id=scenario.user(user_role="internal_user"))
        assert _register(proxy, server_id, key).status_code == 503
        rig.vendors.behave("notion", "ok")

        assert _register(proxy, server_id, key).status_code == 503
        assert _register(proxy, server_id).status_code == 200
