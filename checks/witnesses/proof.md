# Explicit packings

The <!-- const:witnesses -->19<!-- /const --> records in [witnesses.json](witnesses.json)
contain <!-- const:edges -->2861<!-- /const --> host edges in total. The largest host has
<!-- const:largest_order -->24<!-- /const --> vertices. These are selected examples.
The profile names are labels only. The verifier checks the actual edge lists and maps.

For each host of order n, row k−2 describes a tree on 0 through k−1. Its embedding
lists the images of those vertices in order. The verifier checks connectedness,
simplicity, edge counts and injectivity. It then checks disjointness and coverage
in the host and recomputes every host degree. The negative control gives two vertices
of a tree the same image.
