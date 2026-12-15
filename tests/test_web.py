"""The local service accepts source text and shares the command-line engine."""
from concurrent.futures import ThreadPoolExecutor
from threading import Event

import pytest

pytest.importorskip("fastapi")
from fastapi.testclient import TestClient

from veriplanner import engine
from veriplanner.web.server import MAX_BODY, MAX_SOURCE, create_app

SOURCE = r"""#include <stdint.h>
/*@ requires x < 100; ensures \result == x + 1; */
uint32_t bump(uint32_t x) {
    ++x;
    return x;
}
"""
HINTS = {"function": "bump", "cuts": [{"split_index": 1, "assertion": r"x == \old(x) + 1"}]}


@pytest.fixture
def client():
    with TestClient(create_app(), base_url="http://127.0.0.1") as api:
        yield api


def test_web_shares_engine_and_cleans_up_each_request(client, monkeypatch):
    folders = []

    def verify(source, **kwargs):
        assert source.read_text(encoding="utf-8") == SOURCE
        assert source.parent == kwargs.pop("out").parent
        assert kwargs == dict(functions=("bump",), hints=HINTS, scheduler="sequential", budget_s=4)
        folders.append(source.parent)
        return dict(verdict="PROVED", audit_ok=True, wall_s=.2, attempts=3, scheduler="sequential",
                    roots={"bump": "seq"}, plan_id="p", directory=str(source.parent), execution={})

    monkeypatch.setattr(engine, "verify", verify)
    assert client.get("/health").json() == {"ok": True}
    for _ in range(2):
        response = client.post("/verify", json=dict(source=SOURCE, functions=["bump"], hints=HINTS,
                                                     scheduler="sequential", budget_s=4))
        assert response.status_code == 200
        assert response.json() == dict(verdict="PROVED", audit_ok=True, wall_s=.2, attempts=3,
                                       scheduler="sequential", roots={"bump": "seq"}, plan_id="p")
    assert folders[0] != folders[1] and all(not f.exists() for f in folders)


@pytest.mark.parametrize("changes", [
    {"source": "C:/private/input.c"}, {"out": "run"}, {"extra_sources": ["helper.c"]},
    {"hints": "local.json"}, {"hints": {"cuts": [{"split_index": -1}]}},
    {"functions": ["../file"]}, {"scheduler": "invalid"}, {"budget_s": 61},
    {"source": '#include "local.h"\n' + SOURCE}, {"source": "#include <../local.h>\n" + SOURCE},
    {"source": '#includ\\\ne "local.h"\n' + SOURCE}, {"source": '%:include "local.h"\n' + SOURCE},
])
def test_web_rejects_local_paths_and_invalid_options_before_engine(client, monkeypatch, changes):
    monkeypatch.setattr(engine, "verify", lambda *a, **kw: pytest.fail("unexpected solver invocation"))
    assert client.post("/verify", json={"source": SOURCE, **changes}).status_code == 422


def test_web_limits_body_and_host(client):
    assert client.get("/health", headers={"host": "example.org"}).status_code == 400
    assert client.post("/verify", content=b"{}").status_code == 415
    assert client.post("/verify", json=dict(source=SOURCE + " " * MAX_SOURCE)).status_code == 413
    chunks = iter((b" " * MAX_BODY, b"{}"))
    assert client.post("/verify", headers={"content-type": "application/json"}, content=chunks).status_code == 413


def test_web_reports_busy_and_hides_backend_paths(client, monkeypatch):
    started, release = Event(), Event()

    def verify(source, **kwargs):
        started.set()
        assert release.wait(5)
        raise OSError("private report path")

    monkeypatch.setattr(engine, "verify", verify)
    with ThreadPoolExecutor(max_workers=1) as pool:
        first = pool.submit(client.post, "/verify", json={"source": SOURCE})
        try:
            assert started.wait(5)
            assert client.get("/health").status_code == 200
            assert client.post("/verify", json={"source": SOURCE}).status_code == 429
        finally:
            release.set()
        response = first.result()
        assert response.status_code == 503
        assert "private" not in response.text
