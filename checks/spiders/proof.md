# Packing two-spiders with up to one length-two arm per four edges

Let each order-k tree be obtained from a star by subdividing sₖ distinct edges once, with 4sₖ ≤ k−1. Every such sequence packs. This improves the sufficient coefficient in [Gubanyi](https://ejgta.org/index.php/ejgta/article/download/1032/pdf_354) for that family. The exchange of a pendant edge is his. The second matching and replacement arguments below are the extra steps.

## Choosing the exchanges

Start with any packing through m. Every edge of the complete host is present in exactly one color. Initially choose a maximal set D of vertex-disjoint pendant edges directly at the roots, all in different colors. Remove their endpoints and call the remaining vertex set L. Each color used in D loses its root. Each unused color has no direct pendant edge inside L, by maximality.

Set aside the outer arm edges in each used color and the inner arm edges in each unused color. Their union B has at most ∑sₖ ≤ m(m−1)/8 edges. Every remaining edge inside L is the outer edge of an arm of an unused color. In each color these available edges form a matching with at most m/4 edges.

Take a maximum matching M of available edges using each color at most once. Write t = |D| + |M|, let R be the r = m−2t uncovered vertices, and let h count colors of M with at least two available edges in R. Let U consist of the 2h endpoints of the M edges in these colors.

No available edge of a color outside M can join R to R or to U. The first would enlarge M directly. For an edge from a vertex v in R to an endpoint in U, replace the matching edge at that endpoint by a spare edge of its own color in R avoiding v. There is one since the two spares are disjoint. Now add the proposed edge.

Count ordered pairs from R to R ∪ U, allowing the diagonal. The diagonal contributes r and B contributes at most m(m−1)/4. Each of the h colors contributes at most m/2 ordered pairs. Each other color of M contributes at most two pairs within R and at most 2h across, since it is a matching. Thus

    r(r+2h) ≤ r + m(m−1)/4 + hm/2 + t(2+2h).

If t < sₘ₊₁, then 4t + 4 ≤ m, so 2r ≥ m+4. Hence 2rh ≥ hm/2 + 2th and r(r−1) > m(m−1)/4 + 2t, impossible.

## Relocation

Take any sₘ₊₁ of the chosen edges. In each of their colors move the chosen leaf to the new vertex x. The old color now uses the new edge from x to the former parent. The old parent–leaf edge and the new x–leaf edge together give a two-leg of the next spider. All other old vertices are direct leaves at x. The matching conditions guarantee disjoint images and distinct moved colors.

## Finite checks

The reference script checks the count through m = <!-- const:max_m -->240<!-- /const --> and constructs <!-- const:sequences -->1954<!-- /const --> packing prefixes through order <!-- const:max_order -->12<!-- /const -->, with direct and outer edges distinguished. An additional synthetic case forces the second-stage replacement. The checks are a regression of the construction and arithmetic. Lean handles the universal quantifier independently. Use `--self-test` to plant a repeated endpoint and `--self-test --control` for the valid case.
