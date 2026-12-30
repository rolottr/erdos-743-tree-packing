"""Independent directed leaf exchange and complete-host checks."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


class Violation(Exception):
    pass


def require(value, name):
    if not value:
        raise Violation(name)


def tree(k, family):
    d = 0
    while 8 * (d+1) * (d+2) < k:
        d += 1
    if family == 3:
        family = k % 3
    return tuple([0]*(k-d-1) + [
        (k-d+j-1 if family == 0 else 1 if family == 1 else j+1) for j in range(d)])


def inspect(rows):
    n = len(rows)+1
    seen, a = set(), {}
    for i, (parents, f) in enumerate(rows):
        require(len(f) == len(set(f)) == len(parents)+1 == i+2, "injection")
        require(set(f) <= set(range(n)), "host")
        internal = set(parents)
        for v, u in enumerate(parents, 1):
            require(0 <= u < v, "tree")
            e = tuple(sorted((f[u], f[v])))
            require(e not in seen, "overlap")
            seen.add(e)
            if u == 0 and v not in internal:
                a[f[v], f[0]] = i
    require(seen == set(combinations(range(n), 2)), "complete host")
    return a


def step(rows, parents, a, plant=False):
    m = len(rows)+1
    d = sum(p != 0 for p in parents)
    b, h = 2*d, d+1
    require(h * (m*(m-1) - 2*len(a) + 2*m*b) <= m*m, "budget")
    good = [set(range(m))]
    for _ in range(h):
        s = good[-1]
        good.append({x for x in s if sum((x,y) in a for y in s) >= b})
    require(good[-1], "pruning")
    active = {v for v, p in enumerate(parents, 1) if p != 0 or v in parents}
    require(len(active) <= b, "forest size")
    depth, g, used, moves = [0], {0:m}, {m}, {}
    for v, p in enumerate(parents, 1):
        depth.append(depth[p]+1)
        if v not in active:
            continue
        require(depth[v] <= h, "height")
        choices = sorted(x for x in good[h-depth[v]]-used if p == 0 or (g[p], x) in a)
        require(choices, "forest extension")
        g[v] = choices[0]
        used.add(g[v])
        if p:
            e = (g[v], g[p]) if plant else (g[p], g[v])
            require(e in a, "orientation")
            i = a[e]
            require(i not in moves, "repeated row")
            moves[i] = g[p]
    free = iter(sorted(set(range(m))-used))
    f = tuple(g[v] if v in g else next(free) for v in range(m+1))
    new = [(t, tuple(m if moves.get(i) == x else x for x in old))
           for i, (t, old) in enumerate(rows)]
    return new + [(parents, f)]


def main():
    test = "--self-test" in sys.argv
    limit = 17 if test else 145
    digest = sha256()
    for family in range(1 if test else 4):
        rows = []
        for k in range(2, limit+1):
            rows = step(rows, tree(k, family), inspect(rows), test and "--control" not in sys.argv)
        inspect(rows)
        digest.update(json.dumps(rows, separators=(",", ":")).encode())
    if test:
        print("CONTROL_OK valid directed forest")
        return
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": sha256(path.read_bytes()).hexdigest(),
                "constants": {"limit": limit}}
    require(json.loads(path.with_name("constants.json").read_text()) == manifest, "constants")
    print(json.dumps({"orders": limit, "families": 4, "injections": True, "partition": True,
                      "witness_stream_sha256": digest.hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc)
        sys.exit(10)
