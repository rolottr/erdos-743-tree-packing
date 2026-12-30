# Packing trees with a hub of large degree, without a height bound

For every k from 2 through n let dₖ = k−1−Δ(Tₖ). If 8dₖ(dₖ+1) ≤ k−1 throughout, the trees pack in Kₙ. The integer inequality permits dₖ of order √k. No assumption on the forest off the maximum-degree vertex is needed.

## Directed host

Pack through m and choose a root of maximum degree for each tree. Write d for the maximum of the defects through m+1. Orient each old root–leaf edge toward its root. Edges not oriented are exceptional. In each row there are at most d edges off the root and at most d non-leaf neighbors of the root. The latter can each be charged to a different distance-two vertex, by acyclicity. Thus the number B of exceptional edges is at most 2md. The same count for the next tree gives at most b = 2d vertices outside the root and its direct leaves. Their depths are at most H = d+1 since a path starting at the root has at most one edge incident to it. We have

    H(2B + 2mb) ≤ 8md(d+1) ≤ m².

## A directed forest

Start with all old host vertices and repeatedly delete simultaneously those with fewer than b outneighbors in the current set. Some vertex survives H rounds. Otherwise partition all vertices by deletion round, writing aᵢ for the group sizes. Each group spans at most (b−1)aᵢ arcs, and every remaining pair inside it is exceptional. When b > 0, Cauchy–Schwarz gives

    m² ≤ H∑aᵢ² ≤ H(2B + (2b−1)m) < m².

For b = 0 nothing is deleted. This argument also yields a criterion using the actual B, a bound b on the vertices to place and the actual height H of the new tree.

Embed the new tree's off-root forest after omitting the direct leaves. Orient from parents to children. Map the root to the new vertex x. Place each vertex at depth j ≥ 1 on an unused old vertex surviving H−j rounds. For j = 1 use the b surviving outneighbors from a vertex left after H rounds. Otherwise choose from the b surviving outneighbors of the parent. There are fewer than b previous assignments each time. Complete the injection by filling the omitted leaves.

Each directed edge y → z in this forest has a distinct head z. In its old color y is a direct leaf of the root z. The colors are automatically distinct because each has only one root. Relocate y to x in that color. This frees y–z and uses x–z. All heads are images of vertices of depth at least two. Every remaining incident edge required at x is therefore free. A label can move in several colors and serve as a head in another. No disjointness between parent and child roles is needed.

## Checks

The verifier builds every row in four families through order <!-- const:limit -->145<!-- /const -->. Each family uses the largest permitted defect at every order, including paths of full permitted depth, multiple children, subdivided arms, and a mixture. It checks all injections and partitions after every step. The finite calculation tests the construction independently of the unbounded proof. The planted fault reverses one required directed edge. The positive control keeps its orientation.

## Fixed positive height H

If every tree has a vertex at distance at most H from every vertex, with degree defect dₖ satisfying 6Hdₖ ≤ k−1, take those vertices as roots. Their core sizes bₖ satisfy 3Hbₖ ≤ k−1. For the next tree through order m+1, 6H∑_{k≤m} bₖ ≤ m(m−1) and 6Hmbₘ₊₁ ≤ 2m². Adding gives the directed forest criterion with B ≤ ∑_{k≤m} bₖ. This allows a linear degree defect at fixed H. See `Erdos743/Height.lean`.
