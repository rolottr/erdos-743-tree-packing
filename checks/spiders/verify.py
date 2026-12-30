"""Exact finite regression of a two-stage rainbow exchange for two-spiders."""
from itertools import combinations
import hashlib
import json
from pathlib import Path
import sys


class Violation(Exception):
    pass


def require(condition, name):
    if not condition:
        raise Violation(name)


def endpoints(moves):
    return {v for pair in moves.values() for v in pair}


def validate(moves):
    require(len(endpoints(moves)) == 2 * len(moves), "repeated endpoint")


def augment(moves, sets):
    validate(moves)
    hit = endpoints(moves)
    for i, arms in enumerate(sets):
        if i in moves:
            continue
        for e in arms:
            if hit.isdisjoint(e):
                return {**moves, i: e}
            for j, old in moves.items():
                if not (hit - set(old)).isdisjoint(e):
                    continue
                for spare in sets[j]:
                    if (hit | set(e)).isdisjoint(spare):
                        return {**moves, j: spare, i: e}
    return None


def two_stage(target, direct, outer):
    moves = {}
    for i, ds in enumerate(direct):
        for e in ds:
            if endpoints(moves).isdisjoint(e):
                moves[i] = e
                break
    if len(moves) >= target:
        return dict(list(moves.items())[:target])
    hit = endpoints(moves)
    sets = [[] if i in moves else [e for e in arms if hit.isdisjoint(e)]
            for i, arms in enumerate(outer)]
    more = {}
    while len(moves) + len(more) < target:
        more = augment(more, sets)
        require(more is not None, "unable to augment")
    moves.update(more)
    validate(moves)
    return moves


def inspect(rows):
    n = len(rows) + 1
    used = set()
    direct, outer = [], []
    for k, (s, f) in enumerate(rows, 2):
        require(len(f) == len(set(f)) == k and set(f) <= set(range(n)), "injection")
        direct.append([(f[0], v) for v in f[2*s + 1:]])
        outer.append([(f[2*i+1], f[2*i+2]) for i in range(s)])
        inner = [(f[0], u) for u, _ in outer[-1]]
        for a, b in direct[-1] + inner + outer[-1]:
            e = min(a, b), max(a, b)
            require(e not in used, "overlap")
            used.add(e)
    require(used == set(combinations(range(n), 2)), "complete host")
    return direct, outer


def step(rows, s, direct, outer):
    m = len(rows) + 1
    chosen = two_stage(s, direct, outer)
    validate(chosen)
    new = []
    for i, (q, f) in enumerate(rows):
        if i in chosen:
            _, leaf = chosen[i]
            f = tuple(m if u == leaf else u for u in f)
        new.append((q, f))
    g = [m]
    for a, b in chosen.values():
        g.extend([b, a])
    g.extend(sorted(set(range(m)) - set(g)))
    return new + [(s, tuple(g))]


def calibration(plant):
    moves = augment({0: (0, 1)}, [[(0, 1), (2, 3), (4, 5)], [(0, 2)]])
    require(moves == {0: (4, 5), 1: (0, 2)}, "spare replacement")
    if plant:
        moves[0] = (2, 3)
    validate(moves)
    print("CONTROL_OK spare replacement")


def main():
    if "--self-test" in sys.argv:
        calibration("--control" not in sys.argv)
        return
    limit = 12
    bound = 240
    margin = None
    for m in range(4, bound + 1):
        for t in range(m // 4):
            r = m - 2*t
            for h in range(t + 1):
                gap = 4*r*(r + 2*h) - (4*r + m*(m - 1) + 2*h*m + 4*t*(2 + 2*h))
                require(gap > 0, "counting contradiction")
                margin = gap if margin is None else min(gap, margin)
    digest = hashlib.sha256()

    def visit(rows):
        direct, outer = inspect(rows)
        digest.update((json.dumps(rows, separators=(",", ":")) + "\n").encode())
        m = len(rows) + 1
        if m == limit:
            return 1
        return 1 + sum(visit(step(rows, s, direct, outer)) for s in range(m // 4 + 1))

    count = visit([])
    calibration(False)
    constants = {"max_m": bound, "max_order": limit, "sequences": count}
    require(count == 1954, "sequence count")
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants": constants}
    require(json.loads(path.with_name("constants.json").read_text()) == manifest, "constants")
    print(json.dumps({"checks": constants, "witness_stream_sha256": digest.hexdigest(),
                      "injective": True, "covered": True, "disjoint": True,
                      "min_margin_times_four": margin, "min_margin": margin / 4},
                     sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc)
        sys.exit(10)
