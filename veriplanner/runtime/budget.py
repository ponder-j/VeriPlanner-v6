"""Per-request admission and reuse with an optional shared backend pool."""
from __future__ import annotations

from collections import Counter, OrderedDict, deque
from contextlib import contextmanager
from math import inf, isfinite
from threading import Condition
from time import perf_counter


class ResourcePool:
    """Admit requests under both limits atomically, without nested reservations."""

    def __init__(self, max_slots, max_mem_mb):
        if any(type(n) is not int or n < 1 for n in (max_slots, max_mem_mb)):
            raise ValueError("pool limits must be positive integers")
        self.max_slots, self.max_mem_mb = max_slots, max_mem_mb
        self.condition = Condition()
        self.pending = deque()
        self.slots = self.memory = self.peak_slots = self.peak_memory = 0

    def ready(self, ticket):
        # Skip requests at their local ceiling. Preserve FIFO for the other
        # memory consumers, even when the first needs several slots to free up.
        owner, slots, memory, _ = ticket
        if (not owner._fits(slots, memory) or self.slots + slots > self.max_slots
                or self.memory + memory > self.max_mem_mb):
            return False
        if memory == 0:
            return True
        for waiting in self.pending:
            if waiting is ticket:
                return True
            other, cpu, mem, _ = waiting
            if mem and other._fits(cpu, mem):
                return False
        return False

    def snapshot(self):
        with self.condition:
            return dict(maxSlots=self.max_slots, maxMemMb=self.max_mem_mb,
                        activeSlots=self.slots, activeMemMb=self.memory, queued=len(self.pending),
                        peakSlots=self.peak_slots, peakMemMb=self.peak_memory)


class ResourceBudget:
    """Shared by all copies of a runner, including tool-specific overlays.

    CPU and memory are reservations for active work, not sampled process RSS.
    Queue time consumes the caller's timeout. A waiter never holds a reservation.
    """

    def __init__(self, max_slots, max_mem_mb, *, deadline=None, parallel_proofs=True,
                 cache_size=512, pool=None, preferred_coq=()):
        if any(type(n) is not int or n < 1 for n in (max_slots, max_mem_mb, cache_size)):
            raise ValueError("resource and cache limits must be positive integers")
        if deadline is not None and not isfinite(deadline):
            raise ValueError("expected a finite deadline")
        self._pool = pool or ResourcePool(max_slots, max_mem_mb)
        self.max_slots = min(max_slots, self._pool.max_slots)
        self.max_mem_mb = min(max_mem_mb, self._pool.max_mem_mb)
        self.deadline = inf if deadline is None else deadline
        self.parallel_proofs = parallel_proofs and self.max_slots > 1
        self.preferred_coq = frozenset(preferred_coq)
        self._condition = self._pool.condition
        self._slots = self._memory = self._peak_slots = self._peak_memory = 0
        self._wait_s = 0.0
        self._calls = Counter()
        self._seconds = Counter()
        self._slot_seconds = 0.0
        self._started = perf_counter()
        self._wait_by_tool = Counter()
        self._max_seconds = Counter()
        self._expired = Counter()
        self._timeline = []
        self._dropped = 0
        self._hits = Counter()
        self._capacity = cache_size
        self._cache = OrderedDict()
        self._building = set()

    def _fits(self, slots, mem_mb):
        return self._slots + slots <= self.max_slots and self._memory + mem_mb <= self.max_mem_mb

    @contextmanager
    def admit(self, tool, slots, mem_mb, timeout_s, cancel_event=None):
        if (type(slots) is not int or type(mem_mb) is not int or
                not 1 <= slots <= self.max_slots or not 0 <= mem_mb <= self.max_mem_mb):
            raise ValueError(f"{tool} exceeds the request resource limits")
        if not isfinite(timeout_s) or timeout_s < 0:
            raise ValueError("invalid execution timeout")
        start = perf_counter()
        end = min(start + timeout_s, self.deadline)
        pool = self._pool
        ticket = (self, slots, mem_mb, object())
        with self._condition:
            pool.pending.append(ticket)
            try:
                while True:
                    remaining = end - perf_counter()
                    if remaining <= 0 or cancel_event is not None and cancel_event.is_set():
                        self._expired[tool] += 1
                        raise TimeoutError(f"{tool} expired or cancelled before admission")
                    # A CPU-only implication may use a free slot even while a
                    # compiler is waiting for RAM. Otherwise a short guard can
                    # expire behind several minutes of kernel checking.
                    if pool.ready(ticket):
                        break
                    self._condition.wait(min(remaining, .05) if cancel_event is not None else remaining)
                pool.slots += slots
                pool.memory += mem_mb
                pool.peak_slots = max(pool.slots, pool.peak_slots)
                pool.peak_memory = max(pool.memory, pool.peak_memory)
                self._slots += slots
                self._memory += mem_mb
                self._peak_slots = max(self._peak_slots, self._slots)
                self._peak_memory = max(self._peak_memory, self._memory)
                self._calls[tool] += 1
            finally:
                pool.pending.remove(ticket)
                self._condition.notify_all()
                entered = perf_counter()
                self._wait_s += entered - start
                self._wait_by_tool[tool] += entered - start
        try:
            if entered >= end:
                raise TimeoutError(f"{tool} expired during admission")
            yield end - entered
        finally:
            with self._condition:
                finished = perf_counter()
                pool.slots -= slots
                pool.memory -= mem_mb
                self._slots -= slots
                self._memory -= mem_mb
                self._seconds[tool] += finished - entered
                # This aggregate includes all reservations, even after the timeline fills.
                self._slot_seconds += slots * (finished - entered)
                self._max_seconds[tool] = max(self._max_seconds[tool], finished - entered)
                if len(self._timeline) < 2048:
                    self._timeline.append(dict(tool=tool, slots=slots, memMb=mem_mb,
                                               queuedS=round(start - self._started, 6),
                                               startS=round(entered - self._started, 6),
                                               endS=round(finished - self._started, 6)))
                else:
                    self._dropped += 1
                self._condition.notify_all()

    def shared(self, kind, key, timeout_s, compute, successful):
        """Coalesce identical tasks. Store only immutable positive results.

        Each waiter has its own deadline. Failed builders release the key and
        allow the next waiter to retry with its own remaining budget.
        """
        end = min(perf_counter() + timeout_s, self.deadline)
        token = (kind, key)
        with self._condition:
            while True:
                remaining = end - perf_counter()
                if remaining <= 0:
                    raise TimeoutError(f"timeout waiting for {kind}")
                if token in self._cache:
                    self._hits[kind] += 1
                    self._cache.move_to_end(token)
                    return self._cache[token]
                if token not in self._building:
                    self._building.add(token)
                    break
                self._condition.wait(remaining)
        try:
            value = compute(remaining)
            if successful(value):
                with self._condition:
                    self._cache[token] = value
                    if len(self._cache) > self._capacity:
                        self._cache.popitem(last=False)
            return value
        finally:
            with self._condition:
                self._building.remove(token)
                self._condition.notify_all()

    def snapshot(self):
        with self._condition:
            return dict(maxSlots=self.max_slots, maxMemMb=self.max_mem_mb,
                        peakSlots=self._peak_slots, peakMemMb=self._peak_memory,
                        activeSlots=self._slots, activeMemMb=self._memory,
                        queueWaitS=round(self._wait_s, 6), calls=dict(self._calls),
                        slotSeconds=self._slot_seconds,
                        toolWallS={k: round(v, 6) for k, v in self._seconds.items()},
                        toolQueueWaitS={k: round(v, 6) for k, v in self._wait_by_tool.items()},
                        toolMaxWallS={k: round(v, 6) for k, v in self._max_seconds.items()},
                        expiredBeforeStart=dict(self._expired),
                        timeline=sorted((e.copy() for e in self._timeline), key=lambda e: e["startS"]),
                        timelineDropped=self._dropped,
                        cacheHits=dict(self._hits))
