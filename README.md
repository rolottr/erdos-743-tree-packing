# Erdős #743 · Four sufficient conditions for tree packing in Lean 4

**The unrestricted Gyárfás–Lehel tree packing conjecture remains open.**
For each order $k$ from $2$ through $n$, choose a tree $T_k$ on $k$ vertices.
[Erdős problem #743](https://www.erdosproblems.com/743) asks whether the trees
can always be embedded in $K_n$ with pairwise disjoint edge sets. Their vertices
may overlap. The trees have $1+2+\cdots+(n-1)=\binom n2$ edges altogether
for $n\ge 2$, so a packing uses every host edge.

This project proves the following four cases for every $n$. Choose one row and
apply its condition to **every** $T_k$. Roots and defects may vary with $k$.
For a root $r$, write $d=k-1-\deg(r)$.

| Case | Condition on the order-$k$ tree | Lean source |
| --- | --- | --- |
| P4 · Vertex cover | Two vertices meet all edges. Stars, double stars and two hubs at distance two may occur in any order. | [Main](Erdos743/Main.lean) |
| P5 · Two-spiders | Subdivide $s$ distinct edges of a star once each, with $4s\le k-1$. | [Spiders](Erdos743/Spiders.lean) and [Natural](Erdos743/Natural.lean) |
| P6 · High degree | Some root satisfies $8d(d+1)\le k-1$. Branch shapes are unrestricted. | [Hubs](Erdos743/Hubs.lean) |
| P6 · Fixed height | Fix one positive integer $H$ for the whole family. Some root is within distance $H$ of every vertex and satisfies $6Hd\le k-1$. | [Height](Erdos743/Height.lean) |

The two P5 declarations express the same case through a model of the arms and through distances
and degrees. In the latter, all vertices lie within distance two of the root, every other vertex
has degree at most two, and $d$ counts the length-two arms. The interval is empty for $n=0,1$.

## Verify the release

Use Bash, Python 3.10 or later, Git, GNU sha256sum and [Elan](https://github.com/leanprover/elan).
From the repository root, run

```sh
lake exe cache get
./verify.sh
```

[Lean 4.34.1](lean-toolchain) and [Mathlib at d13f23b](lake-manifest.json) are pinned.
The script checks [SHA256SUMS](SHA256SUMS), scans the Lean sources for proof placeholders,
runs the finite checks with positive and negative controls, builds the library and checks
the five declarations below. It requires exactly `propext`, `Classical.choice` and
`Quot.sound` for each of those declarations and seven supporting results.
Run `python3 checks/audit.py finite` to replay just the finite checks.

## Statement and scope

[Basics.lean](Erdos743/Basics.lean) uses the four-line `IsPacking` definition verbatim from
[Formal Conjectures at a11993e](https://github.com/google-deepmind/formal-conjectures/blob/a11993e6a5e9e8082797b3cd6b69486e32320a1d/FormalConjectures/ErdosProblems/743.lean)
(Git blob `f75e4705fd6608668dd590e2da5374f9c9a565ce`).
[The audit](checks/Audit.lean) checks definitional equality with a separately namespaced copy
under this project's imports and checks that every result yields that packing.
The verification script also checks both copies against the pinned definition's SHA-256.
Each theorem retains the upstream index set and tree assumption and adds a structural hypothesis.
The project does not import the upstream conjecture or prove its unrestricted statement.

### Signatures in namespace `Erdos743`

```lean
theorem erdos_743_two_cover (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hc : ∀ k ∈ Set.Icc 2 n, TwoCover (T k)) :
    IsPacking n (Set.Icc 2 n) T

theorem erdos_743_quarter_spiders (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.QuarterSpider (T k)) :
    IsPacking n (Set.Icc 2 n) T

theorem erdos_743_two_spiders (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.ShortArms (T k)) :
    IsPacking n (Set.Icc 2 n) T

theorem erdos_743_high_degree (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.HighDegree (T k)) :
    IsPacking n (Set.Icc 2 n) T

theorem erdos_743_bounded_height (H n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hH : 0 < H)
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.BoundedHeight H (T k)) :
    IsPacking n (Set.Icc 2 n) T
```

## How the proofs extend a packing

In a packing through order $m$, give each old tree its own color. Add a fresh host
vertex $x$. In each color, at most one old vertex image moves to $x$.

* [Two covering vertices](checks/cover_two/proof.md). A count finds a vertex with a leaf neighbor
  that belongs to enough colors. Subset sums of its degrees free exactly the edges needed by
  the smaller hub. The finite check visits 5,040 shape sequences at order nine.
* [Two-spiders](checks/spiders/proof.md). A first matching uses leaves adjacent to roots.
  A second matching can use the outer edges of length-two arms in other colors.
  The verifier checks 1,954 prefixes through order twelve.
* [High degree and fixed height](checks/hubs/proof.md). Orient direct leaf edges toward roots,
  prune the directed host and place a forest in the surviving sets. The height bound controls
  how many pruning rounds are needed. The verifier constructs four families through order 145.

## Why a fixed packing can obstruct relocation

Read each string as the successive vertex labels of one path. The paths
`03`, `062`, `0531`, `04152`, `012463`, `0234561` partition $K_7$.
Their endpoints use just four labels, $0,1,2,3$.

If the relocated paths stay edge-disjoint, the degree left at each old vertex $v$ is
one plus the sum of degrees moved away from $v$. An eighth-order path needs degree two
at five or more old vertices. Each would have to lose exactly one degree, requiring
five distinct old endpoint labels. Only four are available.

[The verifier](checks/relocation/verify.py) tries all 20,160 choices of zero or one move
per path. Exactly 1,500 keep the paths disjoint. In every case the remaining graph has a
vertex of degree at least three. A [different packing](checks/relocation/proof.md) through
order eight succeeds. This obstruction concerns the extension rule for this particular
prefix. It gives no counterexample to the conjecture.

[The witness check](checks/witnesses/proof.md) separately replays 19 explicit families,
five on 12 vertices and fourteen on hosts of orders 16–24. It checks all 2,861 image
edges. These examples do not establish a universal finite bound.

## Related work and status on 30 December 2026

[Gyárfás and Lehel](https://www.erdosproblems.com/743) treated stars and paths and the
case of at most two non-stars. [Fishburn](https://doi.org/10.1002/jgt.3190070309)
proved the result through order nine and gave parity constructions for special classes.
His balanced-array theorem addresses the degree-sum relaxation.
[Guichard and Massman](https://combinatorialpress.com/jcmcc-articles/volume-008/a-note-on-packing-complete-graphs-with-trees/)
report verification through order eleven.

[Gubanyi](https://www.ejgta.org/index.php/ejgta/article/view/1032) proves the two-spider
case with $s\le ((3-\sqrt{5})/4)(k-1)$. The second matching in P5 raises this sufficient
coefficient from about 0.191 to 0.25. December reports on
[triple systems](https://zenodo.org/records/24733726) and
[directed cycles](https://zenodo.org/records/24766675) preserve a fixed prefix.
[Txena](https://erdosproblemaday.com/submission/93h59g) studies local extensions in
Fishburn's host, and [Italiano](https://github.com/tanoy2k/erdos-743-lean4-bounds)
gives Lean results for near-star families under other restrictions.

[Uyar](https://zenodo.org/records/24765084) reports Lean verification through 14,
partial coverage of 15 and infinite families including double stars and paired spiders.
[Koç](https://zenodo.org/records/25725914) and
[Carmona](https://github.com/tatet/erdos-743-tree-packing) report certificates through 15.
[Frontier Atlas](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/certificates/erdos-743-parity)
reports a parity certificate through 18. These external reports have not been independently
replayed here. No priority claim is made. [Erdős Ledger](https://erdosledger.com/problems/743)
and [Erdős Problems AI](https://erdosproblems.ai/problems/743) list the full conjecture as open.

## Authorship and license

Nicolas Fernando Martini · <nmartini.dev@gmail.com> · [Citation](CITATION.cff) · [Apache-2.0](LICENSE)

The reproduced `IsPacking` definition is copyright 2026 The Formal Conjectures Authors,
licensed under Apache-2.0.
