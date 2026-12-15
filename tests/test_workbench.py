"""Loopback UI contracts: use the verifier, keep trusted input and evidence local."""

import json
from concurrent.futures import ThreadPoolExecutor
from threading import Event

import pytest

pytest.importorskip("fastapi")
from fastapi.testclient import TestClient

from veriplanner import engine
from veriplanner.engine.session import search_listener
from veriplanner.web import workbench as ui
from veriplanner.web.server import create_app

SIMPLE = dict(
    source=r"/*@ requires \false; ensures \result == 0; */ int f(void) {}",
    tools=["z3"],
    rules=["direct"],
    functions=["f"],
    budget_s=4,
)


@pytest.fixture
def client():
    with TestClient(create_app(), base_url="http://127.0.0.1") as c:
        yield c


def feed(client, payload):
    with client.stream("POST", "/workbench/run", json=payload) as response:
        assert response.status_code == 200
        assert response.headers["content-type"].startswith("application/x-ndjson")
        return [json.loads(line) for line in response.iter_lines()]


def test_assets_without_bundled_data(client):
    page = client.get("/")
    assert page.status_code == 200 and "证明超图" in page.text
    assert "frame-ancestors 'none'" in page.headers["content-security-policy"]
    for file in [
        "app.js",
        "portfolio.js",
        "graph.js",
        "layout.js",
        "overview.js",
        "hints.js",
        "source.js",
        "panels.js",
        "ui.js",
        "workbench.css",
        "logo.svg",
    ]:
        assert client.get("/assets/" + file).status_code == 200
    assert client.get("/workbench/examples").json() == []
    assert client.get("/assets/data/examples.json").status_code == 404
    assert client.get("/workbench/catalog").json()["scheduler"] == "auto"
    assert client.get("/health", headers={"host": "not-local.example"}).status_code == 400


def test_return_ranges_work_for_an_unregistered_function(client):
    source = r"/*@ requires 0 <= y <= 3; ensures \result > 0; */ int next(int y){return y+1;}"
    interval = dict(lower="1", upper="4")
    data = dict(source=source, tools=["z3", "esbmc-bitwuzla"], rules=["domain"])
    url = "/workbench/plan"
    graph = client.post(url, json=data | dict(hints=dict(return_ranges=[interval]))).json()["graph"]
    assert graph["locations"]["clause_count"] == 1
    minimal = client.post(url, json={"source": source, "hints": {"return_ranges": [interval]}}).json()
    assert minimal["selection"]["rules"] == list(ui.DEFAULT_RULES)
    assert "esbmc-bitwuzla" in minimal["selection"]["tools"]
    assert minimal["selection"]["scheduler"] == "auto"
    (edge,) = [r for r in graph["routes"] if r["action"] == "frame_return"]
    assert edge["params"]["return_post"] == r"1 <= \result <= 4"
    assert graph["goals"][edge["premises"][2]]["body"] == "return y+1;"
    for bad in ({"lower": "y"}, {"clauses": [2]}, {"upper": "0"}):
        response = client.post(url, json=data | dict(hints=dict(return_ranges=[interval | bad])))
        assert response.status_code == 422


def test_local_rejections():
    assert ui.event({"verdict": "DISPROVED", "tool": "z3", "diagnostic": "[x = -1, y = 4]"})[
        "witness"
    ] == {"x": "-1", "y": "4"}


@pytest.mark.parametrize("scheduler", ["auto", "auto-frozen"])
def test_real_z3_stream_with_audited_route_and_no_private_paths(client, scheduler):
    payload = SIMPLE | {"scheduler": scheduler}
    preview = client.post("/workbench/plan", json=payload).json()
    events = feed(client, payload)
    assert [r["kind"] for r in events] == ["started", "finished", "auditing", "result"]
    first, done, _, last = [r["data"] for r in events]
    assert first["route"] == done["route"] == last["accepted"][first["target"]]
    assert last["summary"]["audit_ok"] and last["summary"]["plan_id"] == preview["plan_id"]
    assert last["events"] == [done]
    assert all(
        key not in json.dumps(events)
        for key in ["diagnostic", "directory", "veriplanner-ui-", "sources"]
    )
    assert search_listener.get() is None


def test_unclosed_carries_no_false_credit(client):
    source = r"/*@ requires x>0; ensures \result>0; */ int f(int x){return x;}"
    events = feed(client, SIMPLE | dict(source=source))
    assert [e["kind"] for e in events] == ["result"]
    result = events[0]["data"]
    assert result["summary"]["verdict"] == "UNCLOSED" and not result["accepted"]


@pytest.mark.parametrize(
    "override",
    [
        {"source": "C:/secret.c"},
        {"preset": "../frames.py"},
        {"scheduler": "joint"},
        {"tools": ["foreign"]},
        {"rules": []},
        {"functions": ["f", "g"]},
        {"cost_profile": "external.json"},
        {"max_slots": 2**31},
        {"max_mem_mb": 2**50},
        {"recipes": {"z3": ["run"]}},
        {"recipes": {"coq-interval": ["not-listed"]}},
        {"hints": {"invariants": ["x"] * 33}},
        {"plugin": "external.py"},
        {"tactics": {"domain": ["run"]}},
    ],
)
def test_restricted_inputs(client, override):
    for path in ("/workbench/plan", "/workbench/run"):
        assert client.post(path, json=SIMPLE | override).status_code == 422
    assert (
        client.post("/workbench/run", headers={"origin": "https://example.com"}, json=SIMPLE).status_code
        == 403
    )


def test_stream_lock_is_shared_and_exceptions_are_sanitized(client, monkeypatch):
    started, release = Event(), Event()

    def fail(source, **opts):
        started.set()
        assert release.wait(4)
        raise RuntimeError("private runner log")

    monkeypatch.setattr(engine, "verify", fail)
    with ThreadPoolExecutor(max_workers=1) as pool:
        pending = pool.submit(feed, client, SIMPLE)
        try:
            assert started.wait(3)
            assert client.post("/verify", json={"source": SIMPLE["source"]}).status_code == 429
            assert client.post("/workbench/plan", json=SIMPLE).status_code == 429
        finally:
            release.set()
        assert pending.result() == [{"kind": "error", "data": {"status": 503}}]
    assert client.post("/workbench/plan", json=SIMPLE).status_code == 200


def test_read_only_locations_unchanged_by_hints_and_verification(client):
    source = r"/*@ requires x >= 0; ensures \result == 0; */ int f(int x){while(x > 0){--x;} return x;}"
    payload = dict(source=source, tools=["z3", "esbmc-bitwuzla"], rules=["seq", "while"])
    before = client.post("/workbench/plan", json=payload).json()["graph"]
    assert not before["routes"]
    loop, tail = before["locations"]["statements"]
    assert loop["can_cut"] and loop["can_invariant"] and not tail["can_cut"]
    assert payload["source"][loop["start"] : loop["end"]].strip().startswith("while")
    payload["hints"] = {"cuts": [{"split_index": 1, "assertion": "x == 0", "invariants": ["x >= 0"]}]}
    after = client.post("/workbench/plan", json=payload).json()["graph"]
    assert after["locations"] == before["locations"]
    assert any(r["action"] == "seq" for r in after["routes"])
    payload["hints"] = {"cuts": [{"split_index": 1, "assertion": "x == 0", "invariants": ["x > 0"]}]}
    result = feed(client, payload)[-1]["data"]
    assert result["graph"]["locations"] == before["locations"]
    assert not result["summary"]["audit_ok"]
    assert any(e["verdict"] == "DISPROVED" for e in result["events"])
