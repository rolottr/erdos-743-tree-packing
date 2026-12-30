"""Small exact regression for the movable two-hub induction, independent of Lean."""
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys


class Violation(Exception):
    pass


def require(condition, label):
    if not condition:
        raise Violation(label)


def shapes(k):
    for separated in (0, 1):
        for p in range(separated, (k - 2 - separated) // 2 + 1):
            yield separated, p


def edges(k, shape):
    separated, p = shape
    yield 0, 2 if separated else 1
    if separated:
        yield 2, 1
    for i in range(2 + separated, k):
        yield (0 if i < 2 + separated + p else 1), i


def check(rows):
    n = len(rows) + 1
    colors = []
    used = set()
    for k, (shape, f) in enumerate(rows, 2):
        require(len(f) == len(set(f)) == k and set(f) <= set(range(n)), "noninjective map")
        adj = {u: set() for u in f}
        for a, b in edges(k, shape):
            i, j = f[a], f[b]
            e = min(i, j), max(i, j)
            require(e not in used, "overlap")
            used.add(e)
            adj[i].add(j)
            adj[j].add(i)
        colors.append(adj)
    require(used == set(combinations(range(n), 2)), "missing host edge")
    return colors


def step(rows, colors, shape):
    m = len(rows) + 1
    sep, p = shape
    if m == 1:
        return [(shape, (0, 1))]
    freq = Counter(v for c in colors for v in c)
    eligible = [(y, j, z) for y in range(m) if 2 * freq[y] > m or m == 2
                for j, c in enumerate(colors) for z in sorted(c.get(y, ())) if c[z] == {y}]
    require(bool(eligible), "no supported frequent vertex")
    y, j, z = eligible[0]
    sums = {0: ()}
    for i, c in enumerate(colors):
        if i != j and y in c:
            for a, part in list(sums.items()):
                sums.setdefault(a + len(c[y]), part + (i,))
    require(set(sums) == set(range(max(sums) + 1)) and p in sums, "subset sum")
    chosen = sums[p]
    small = sorted(u for i in chosen for u in colors[i][y])
    fresh = []
    for i, (s, f) in enumerate(rows):
        v = y if i in chosen else z if sep and i == j else -1
        fresh.append((s, tuple(m if u == v else u for u in f)))
    top = [y, m] + ([z] if sep else []) + small
    top += sorted(set(range(m)) - set(top))
    return fresh + [(shape, tuple(top))]


def calibration(plant):
    rows = []
    for shape in [(0, 0), (0, 0), (0, 1), (1, 1), (1, 1), (1, 2)]:
        rows = step(rows, check(rows), shape)
    if plant:
        rows[0] = rows[0][0], (0, 0)
    check(rows)
    print("CONTROL_OK S(2,0,2)")


def main():
    if "--self-test" in sys.argv:
        calibration("--control" not in sys.argv)
        return
    limit = 9
    counts = Counter()
    digest = hashlib.sha256()

    def visit(rows):
        n = len(rows) + 1
        colors = check(rows)
        counts[n] += 1
        digest.update((json.dumps(rows, separators=(",", ":")) + "\n").encode())
        if n < limit:
            for shape in shapes(n + 1):
                visit(step(rows, colors, shape))

    visit([])
    require([counts[i] for i in range(1, 10)] == [1, 1, 1, 2, 6, 24, 120, 720, 5040],
            "shape catalogue mismatch")
    constants = {"limit": limit, "at_limit": counts[limit], "total": sum(counts.values())}
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants": constants}
    require(json.loads(path.with_name("constants.json").read_text()) == manifest, "constants")
    print(json.dumps({"sequences": counts, "witness_stream_sha256": digest.hexdigest(),
                      "injective": True, "disjoint": True, "covered": True}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc)
        sys.exit(10)
