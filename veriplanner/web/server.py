"""Loopback workbench and compatibility API for single-file requests."""

from __future__ import annotations

import asyncio
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Annotated, ClassVar

from fastapi import FastAPI, HTTPException, Request
from pydantic import BaseModel, ConfigDict, Field
from starlette.concurrency import run_in_threadpool
from starlette.middleware.trustedhost import TrustedHostMiddleware
from starlette.responses import FileResponse, JSONResponse, StreamingResponse
from starlette.staticfiles import StaticFiles

from veriplanner import engine
from veriplanner.ir.proof import DEFAULT_RULES
from veriplanner.planner.calibration import PORTFOLIO_POLICIES
from veriplanner.rules.structural import validate_hints
from veriplanner.runtime.capacity import capacity
from veriplanner.scheduler.policy import ALL_POLICIES, POLICIES
from veriplanner.support._c_source import FP_CONTRACT_OFF, STANDARD
from veriplanner.web import workbench as ui

MAX_BODY = 128 * 1024
MAX_SOURCE = 64 * 1024
_NAME = r"^[A-Za-z_][A-Za-z_0-9]{0,127}$"
_HEADER = re.compile(r"#[ \t]*include[ \t]*<([a-z0-9]+)\.h>")
_FORBIDDEN = re.compile(
    r"\x00|\\[ \t]*[\r\n]|\?\?|%:|\b(?:_Pragma|__pragma|__has_include(?:_next)?|__has_embed)\b"
)


class VerifyRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, allow_inf_nan=False)
    modes: ClassVar = (*POLICIES, *PORTFOLIO_POLICIES)
    source: str
    functions: list[Annotated[str, Field(pattern=_NAME)]] = Field(default_factory=list, max_length=8)
    hints: dict | None = None
    scheduler: str = "auto"
    budget_s: float = Field(default=60, ge=1, le=60)

    def check(self):
        if len(self.source.encode("utf-8")) > MAX_SOURCE:
            raise HTTPException(413, "C source exceeds 64 KiB")
        if self.scheduler not in self.modes or len(set(self.functions)) != len(self.functions):
            raise ValueError("invalid scheduler or duplicate function")
        if "{" not in self.source or "}" not in self.source or _FORBIDDEN.search(self.source):
            raise ValueError("expected a standalone C definition")
        for line in self.source.split("\n"):
            if "#" in line and line.strip() != FP_CONTRACT_OFF:
                header = _HEADER.fullmatch(line.strip())
                if not header or header[1] not in STANDARD:
                    raise ValueError("only standard headers and FP_CONTRACT OFF are allowed")
        if self.hints is not None:
            validate_hints(self.hints)
            if "function" in self.hints and not re.fullmatch(_NAME, self.hints["function"]):
                raise ValueError("invalid hint target")
            cuts = self.hints.get("cuts", [])
            count = len(cuts) + len(self.hints.get("return_ranges", []))
            if count + sum(len(h.get("invariants", [])) for h in [self.hints, *cuts]) > 32:
                raise ValueError("too many candidates")


def _run(payload: VerifyRequest):
    with TemporaryDirectory(prefix="veriplanner-") as folder:
        source = Path(folder) / "input.c"
        source.write_bytes(payload.source.encode("utf-8"))
        report = engine.verify(
            source,
            functions=tuple(payload.functions),
            hints=payload.hints,
            scheduler=payload.scheduler,
            budget_s=payload.budget_s,
            out=Path(folder) / "run",
        )
        # Only return a summary. File paths and raw solver logs stay local.
        return {k: report[k] for k in ui.SUMMARY if k in report}


class WorkbenchRequest(VerifyRequest):
    modes: ClassVar = (*ALL_POLICIES, *PORTFOLIO_POLICIES)
    functions: list[Annotated[str, Field(pattern=_NAME)]] = Field(default_factory=list, max_length=1)
    tools: list[str] = Field(
        default_factory=lambda: list(ui.TOOLS), min_length=1, max_length=len(ui.TOOLS)
    )
    rules: list[str] = Field(
        default_factory=lambda: list(DEFAULT_RULES), min_length=1, max_length=len(DEFAULT_RULES)
    )
    recipes: dict[str, list[str]] = Field(default_factory=dict)
    max_slots: int = Field(default_factory=lambda: capacity().slots, ge=1)
    max_mem_mb: int = Field(default_factory=lambda: capacity().memory_mb, ge=1)

    def check(self):
        super().check()
        host = capacity()
        if self.max_slots > host.slots or self.max_mem_mb > host.memory_mb:
            raise ValueError("request exceeds detected capacity")
        for values, allowed in ((self.rules, DEFAULT_RULES), (self.tools, ui.TOOLS)):
            if len(set(values)) != len(values) or set(values) - set(allowed):
                raise ValueError("unsupported workbench selection")
        ui.setup(self)


async def _payload(request, model):
    if request.headers.get("content-type", "").partition(";")[0].strip().lower() != "application/json":
        raise HTTPException(415, "Expected application/json")
    body = bytearray()
    async for chunk in request.stream():
        if len(body) + len(chunk) > MAX_BODY:
            raise HTTPException(413, "Request exceeds 128 KiB")
        body.extend(chunk)
    try:
        payload = model.model_validate_json(body)
        payload.check()
        return payload
    except (ValueError, TypeError, RecursionError) as exc:
        raise HTTPException(422, "Invalid C source, hints or verification parameters") from exc


def _error(exc):
    if isinstance(exc, TimeoutError):
        return HTTPException(504, "Verification timed out")
    if isinstance(exc, (ValueError, TypeError, RecursionError)):
        return HTTPException(422, "Unsupported verification input")
    return HTTPException(503, "Verification backend unavailable")


def create_app() -> FastAPI:
    app = FastAPI(title="VeriPlanner", docs_url=None, redoc_url=None)
    app.add_middleware(TrustedHostMiddleware, allowed_hosts=["127.0.0.1", "localhost", "::1"])
    active = asyncio.Lock()
    workers = set()

    @app.middleware("http")
    async def local_only(request: Request, call_next):
        if request.method == "POST":
            origin = request.headers.get("origin")
            if origin and origin != f"{request.url.scheme}://{request.headers.get('host')}":
                return JSONResponse({"detail": "Same origin required"}, status_code=403)
        response = await call_next(request)
        response.headers["Cache-Control"] = "no-store"
        response.headers["X-Content-Type-Options"] = "nosniff"
        response.headers["Content-Security-Policy"] = (
            "default-src 'self'; style-src 'self' 'unsafe-inline'; object-src 'none'; "
            "base-uri 'none'; frame-ancestors 'none'; script-src 'self'"
        )
        return response

    app.mount("/assets", StaticFiles(directory=ui.HERE / "static"), name="assets")

    @app.get("/")
    def home():
        return FileResponse(ui.HERE / "static/index.html")

    @app.get("/workbench/catalog")
    def catalog():
        return ui.catalog_options()

    @app.get("/workbench/examples")
    def presets():
        return []

    @app.get("/health")
    async def health():
        return {"ok": True}

    def available():
        if active.locked():
            raise HTTPException(429, "A verification is already running")

    async def process(request, model, work):
        payload = await _payload(request, model)
        available()
        async with active:
            try:
                return await run_in_threadpool(work, payload)
            except (OSError, RuntimeError, ValueError, TypeError) as exc:
                raise _error(exc) from exc

    @app.post(
        "/verify",
        openapi_extra={
            "requestBody": {
                "required": True,
                "content": {"application/json": {"schema": VerifyRequest.model_json_schema()}},
            }
        },
    )
    async def verify(request: Request):
        return await process(request, VerifyRequest, _run)

    @app.post("/workbench/plan")
    async def plan(request: Request):
        return await process(request, WorkbenchRequest, ui.evaluate)

    @app.post("/workbench/run")
    async def run(request: Request):
        payload = await _payload(request, WorkbenchRequest)
        available()
        await active.acquire()
        loop = asyncio.get_running_loop()
        messages = asyncio.Queue()

        def emit(kind, data):
            loop.call_soon_threadsafe(messages.put_nowait, (kind, data))

        async def worker():
            try:
                result = await run_in_threadpool(ui.evaluate, payload, emit)
                messages.put_nowait(("result", result))
            except Exception as exc:
                messages.put_nowait(("error", {"status": _error(exc).status_code}))
            finally:
                messages.put_nowait(None)
                active.release()

        # Keep the lock until solver cleanup even if the browser disconnects.
        task = asyncio.create_task(worker())
        workers.add(task)
        task.add_done_callback(workers.discard)

        async def stream():
            while (message := await messages.get()) is not None:
                kind, data = message
                yield (
                    json.dumps({"kind": kind, "data": data}, ensure_ascii=False, allow_nan=False) + "\n"
                )

        return StreamingResponse(stream(), media_type="application/x-ndjson")

    return app
