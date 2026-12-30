"""Replay explicit packings of selected families on 12 to 24 vertices."""
from collections import deque
import hashlib
import json
from pathlib import Path
import sys


class Violation(Exception):
    pass


def require(condition, label):
    if not condition:
        raise Violation(label)


def verify_tree_structure(k, edges, label):
    require(k >= 2, f"{label}: invalid order {k}")
    require(len(edges) == k - 1, f"{label}: edge count {len(edges)} != {k - 1}")
    adj = [[] for _ in range(k)]
    seen = set()
    for u, v in edges:
        require(type(u) is int and type(v) is int, f"{label}: non-int vertex")
        require(0 <= u < k and 0 <= v < k and u != v, f"{label}: invalid edge ({u},{v})")
        e = (u, v) if u < v else (v, u)
        require(e not in seen, f"{label}: duplicate tree edge {e}")
        seen.add(e)
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * k
    q = deque([0])
    vis[0] = True
    reached = 0
    while q:
        cur = q.popleft()
        reached += 1
        for nb in adj[cur]:
            if not vis[nb]:
                vis[nb] = True
                q.append(nb)
    require(reached == k, f"{label}: disconnected tree ({reached}/{k})")
    return [len(adj[u]) for u in range(k)]


def verify_witness(name, record):
    n = record["n"]
    trees = record["trees"]
    embeddings = record["embeddings"]
    require(len(trees) == n - 1 and len(embeddings) == n - 1,
            f"{name}: expected {n - 1} trees/embeddings")
    used_edges = set()
    host_deg_sum = [0] * n
    expected_orders = list(range(2, n + 1))
    actual_orders = []
    for idx, (trec, emb) in enumerate(zip(trees, embeddings)):
        k = trec["k"]
        edges = trec["edges"]
        actual_orders.append(k)
        tdeg = verify_tree_structure(k, edges, f"{name}[k={k}]")
        require(len(emb) == k, f"{name}[k={k}]: map length {len(emb)} != {k}")
        require(len(set(emb)) == k, f"{name}[k={k}]: non-injective embedding")
        for v in emb:
            require(type(v) is int and 0 <= v < n, f"{name}[k={k}]: image {v} out of range")
        for u, du in enumerate(tdeg):
            host_deg_sum[emb[u]] += du
        for u, v in edges:
            a, b = emb[u], emb[v]
            e = (a, b) if a < b else (b, a)
            require(e not in used_edges, f"{name}[k={k}]: host edge collision {e}")
            used_edges.add(e)
    require(actual_orders == expected_orders, f"{name}: orders {actual_orders} != 2..{n}")
    expected_edge_count = n * (n - 1) // 2
    require(len(used_edges) == expected_edge_count,
            f"{name}: covered {len(used_edges)} != {expected_edge_count}")
    for v in range(n):
        require(host_deg_sum[v] == n - 1,
                f"{name}: degree conservation failed at v={v}: {host_deg_sum[v]} != {n - 1}")
    return expected_edge_count


def main():
    path = Path(__file__)
    data = json.loads(path.with_name("witnesses.json").read_text())
    if "--self-test" in sys.argv:
        rec = data["all_brooms_half"]
        if "--control" not in sys.argv:
            rec["embeddings"][-1][0] = rec["embeddings"][-1][1]
        verify_witness("all_brooms_half", rec)
        print("CONTROL_OK valid embedding")
        return

    orders = sorted(rec["n"] for rec in data.values())
    require(orders == [12]*5 + [16,17,18,19,19,19,19,19,20,20,20,20,22,24], "orders")
    total = sum(verify_witness(name, rec) for name, rec in sorted(data.items()))
    require(total == 2861, "edge count")
    constants = {"witnesses": len(data), "edges": total, "largest_order": max(orders)}
    manifest = {"script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants": constants}
    require(json.loads(path.with_name("constants.json").read_text()) == manifest, "constants")
    print(json.dumps(constants, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc)
        sys.exit(10)
