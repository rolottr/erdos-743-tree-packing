# Movable packing with two covering vertices

For every sequence of tree shapes having a vertex cover of size at most two, the induction packs all orders. This finite regression checks only the constructed injections. A failed step refutes the implementation or that step of the induction. It does not show that the input cannot pack.

Every such tree is a star, a double star, or two hubs at distance two with private leaves on both ends. The direct case includes a zero smaller leaf count to represent stars. In the separated case the connector is unique by acyclicity. Sorting the two leaf counts removes reversal symmetry. The script visits every mixture through order <!-- const:limit -->9<!-- /const -->. That gives <!-- const:at_limit -->5040<!-- /const --> sequences at the last order and <!-- const:total -->5915<!-- /const --> nodes including order one. It verifies all source injections and the complete host edge partition from scratch at each node.

Run `python3 verify.py --self-test` to plant a repeated image in the order-two map at the first positive-excess balanced triple star. This should yield exit 10. Add `--control` for the valid packing and exit 0. Run without flags to check the constants and print the witness stream digest. All checks use sets and exact integer counts. The Lean proof is independent of the finite run.

## Induction

Pack through m. Call a host vertex supported if some color gives it a leaf neighbor. In a tree covered by two vertices each edge has a supported endpoint. To see this, take a covering endpoint a. If there is no leaf neighbor, every neighbor of a other than the second covering vertex b must be adjacent to b. Acyclicity permits at most one such neighbor, and none when a and b are adjacent. Then a itself is a leaf, so the opposite endpoint is supported.

Every host edge occurs since the tree edge counts sum to the complete graph size. Thus at most one vertex is unsupported, and it misses the order-two color. Write h(v) for the number of colors using v. For m ≥ 3 there is a supported y with 2h(y) > m. Otherwise the sum of all h(v) is at most (m−1)m/2 + m−2, including the case of no unsupported vertex by comparing with the actual integer bound ⌊m/2⌋ ≤ m−2. This contradicts the exact sum m(m+1)/2 − 1.

Fix color c with a leaf z at y. The remaining positive degrees of y have count h(y)−1 ≥ ⌊m/2⌋ and sum ≤ m−2. Their subset sums fill the interval from zero to the sum. Indeed, for positive parts of total less than twice the count, removing any part d ≥ 2 preserves this inequality. The remaining total is at least d−1 by positivity and the original inequality. Induct on the count, using the immediate case of all ones.

Take the new tree with hubs a and b, sorting so a has p ≤ ⌊(m−1)/2⌋ private leaves. The hubs are adjacent or joined by one connector. Choose a subset of colors outside c with total degree p at y. For m = 2 use the empty selection, since p = 0. In each selected color replace the image y by a fresh vertex x. This frees y's edges to a set P of p distinct vertices, occupying the edges from x to P instead. No selected edge meets z at y, since y–z belongs to c. In the connector case move z to x in color c as well. This frees y–z and occupies x–y.

Now map a to y, b to x, private leaves at a to P and the connector, if required, to z. Send the remaining leaves bijectively to unused vertices. All old injections remain injective and disjoint, and the new tree uses exactly the freed or still available edges. The order-two base uses one edge.

The degree lemma alone does not force any packing. The support argument does use the cover restriction. A path on six vertices has a central edge with neither endpoint supported.
