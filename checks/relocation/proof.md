# A path packing which one relocation per row cannot extend

Consider any packing of T₂,…,Tₘ into Kₘ. A relocation replaces one vertex image in a row by the fresh host vertex x. Each row allows zero or one relocation and leaves all other labels unchanged. Suppose the new images remain disjoint. At every old host vertex v, the degree left for Tₘ₊₁ is

    1 + sum of old degrees of copies relocated from v.

Indeed the available degree at v grows by one. Moving a neighbor changes the endpoint of one incident edge but preserves its contribution to degree. Moving v itself removes the entire contribution of that row. The count is exact since the rows had covered Kₘ and the enlarged packing would cover Kₘ₊₁.

For a new path, the expression is at most two and is two at at least m−2 old vertices. Every such vertex must therefore have been a leaf in some row of the previous packing.

Now take the paths 03, 062, 0531, 04152, 012463 and 0234561 on labels 0 through 6, reading each consecutive pair of digits as one edge. They partition K₇ and have only <!-- const:leaves -->4<!-- /const --> distinct endpoints. The necessary five are unavailable. This rules out a universal extension of an arbitrary earlier packing using only these relocations.

The verifier also checks all <!-- const:tested -->20160<!-- /const --> tuples of moves. Of those, <!-- const:disjoint -->1500<!-- /const --> keep the old rows disjoint. Every corresponding remainder has maximum degree above two. Finally, the paths 37, 406, 0752, 05162, 031472, 0124635, 02345671 do partition K₈. Thus the original existence question for this input has a positive answer.

Run `python3 verify.py --self-test` to append the final path to the incompatible prefix and detect an overlap. Use `--self-test --control` for the successful sequence.
