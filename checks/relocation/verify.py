"""Check a relocation obstruction and a distinct successful packing."""
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import sys


class Violation(Exception):
    pass


def require(condition, name):
    if not condition:
        raise Violation(name)


PREFIX = ((0, 3), (0, 6, 2), (0, 5, 3, 1), (0, 4, 1, 5, 2),
          (0, 1, 2, 4, 6, 3), (0, 2, 3, 4, 5, 6, 1))
SUCCESS = ((3, 7), (4, 0, 6), (0, 7, 5, 2), (0, 5, 1, 6, 2),
           (0, 3, 1, 4, 7, 2), (0, 1, 2, 4, 6, 3, 5), (0, 2, 3, 4, 5, 6, 7, 1))


def edges(row):
    return {tuple(sorted(e)) for e in zip(row, row[1:])}


def check_family(rows):
    n = len(rows) + 1
    seen = set()
    for k, row in enumerate(rows, 2):
        require(k == len(row) == len(set(row)), "path injection")
        require(set(row) <= set(range(n)), "host")
        es = edges(row)
        require(seen.isdisjoint(es), "overlap")
        seen.update(es)
    require(seen == set(combinations(range(n), 2)), "complete host")


def counts():
    full = set(combinations(range(8), 2))
    choices = [[edges(row)] + [edges(row[:i] + (7,) + row[i+1:]) for i in range(len(row))]
               for row in PREFIX]
    tested = disjoint = 0
    for new in product(*choices):
        tested += 1
        used = set().union(*new)
        if len(used) != 21:
            continue
        disjoint += 1
        rest = full - used
        require(any(sum(v in e for e in rest) > 2 for v in range(8)), "possible extension")
    return tested, disjoint


def main():
    check_family(PREFIX)
    if "--self-test" in sys.argv:
        if "--control" in sys.argv:
            check_family(SUCCESS)
        else:
            check_family(PREFIX + (SUCCESS[-1],))
        print("CONTROL_OK independent order-eight packing")
        return
    check_family(SUCCESS)
    leaves = {v for row in PREFIX for v in (row[0], row[-1])}
    require(leaves == set(range(4)) and len(leaves) < 7-2, "leaf obstruction")
    tested, disjoint = counts()
    require(tested == 20160 and disjoint == 1500, "relocation enumeration")
    values = {"leaves": len(leaves), "tested": tested, "disjoint": disjoint}
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants": values}
    require(json.loads(path.with_name("constants.json").read_text()) == manifest, "constants")
    print(json.dumps({"prefix": PREFIX, "full": SUCCESS, **values}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc)
        sys.exit(10)
