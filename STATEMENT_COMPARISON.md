# Comparison of the main theorems with the manuscript

This comparison was prepared by OpenAI Codex for author review. It covers
the five declarations in [`Solution.lean`](Solution.lean). It records what
they imply and how the proofs differ from the manuscript.

The source is *Ramsey numbers of loose triangles versus cliques*, by Ayush
Basu, Abhishek Dhawan and Abhishek Methuku, dated 16 December 2026. The
manuscript PDF has SHA-256
`c949be885e96f76e0d0f80f5f3f62b6e91e86403722d4cd623366c9105f2d438`.
The corresponding `Ramsey.tex` has SHA-256
`d0dfe6125e915e3b91f44577183b8810c4ed59b4053ed72896447b2886d331df`.
Neither file is distributed here.

## Statements

A hypergraph on a finite type `V` is a finite set of finite subsets of `V`.
Its vertex set is the whole type, including isolated vertices. A loose
triangle consists of three edges whose pairwise intersections each have
size one and whose common intersection is empty. An independent set is a
set containing no edge.

| Manuscript requirement | Formal representation | Comparison |
| --- | --- | --- |
| Loose triangle, `eq: loose triangle def` | [`Loose` and `Free`](Challenge.lean#L24) | Each pair intersects in one vertex. An empty triple intersection forces the three intersection vertices to be distinct. With edges of size at least three, repeated edges cannot satisfy the pairwise condition. |
| Theorem 1.2, `thm:Ramsey` | [`ramsey_upper`](Solution.lean#L19) | For fixed $r\ge3$, one $C>0$ works for all $t\ge3$. The order $n$ is chosen before the red edge family. A blue clique is an independent set of size exactly $t$. |
| Theorems 1.3 and 3.1, `thm:main` and `thm:main2` | [`independence_bound`](Solution.lean#L29) | The edge sizes can vary from $3$ to $r$. The constant $D$ depends only on $r$. Taking cube roots gives the stated bound with $c_r=D^{-1/3}$. Lean includes $n=2$ and proves a strict inequality. |
| Theorem 1.4, `thm:degree` | [`degree_bound`](Solution.lean#L37) | A single $a>0$ works for all real $d\ge2$. For $n>0$, the sum of the degrees is three times the number of triples. For $n=0$, the bound holds with the empty set. |
| Theorem 5.1, `thm:lower` | [`ramsey_lower`](Solution.lean#L45) | For every sufficiently large integer $t$ the same finite 3-graph has both exclusions and has no independent $t$-set. Its order is at least $2^{-19}t^{3/2}/\sqrt{\log t}$. |
| Theorem 6.1, `thm:all-lower` | [`ramsey_lower_all`](Solution.lean#L60) | For each $r\ge3$ there are $c_r>0$ and $t_0(r)$ such that for every integer $t\ge t_0(r)$ one $r$-graph on at least $c_r t^{3/2}/\sqrt{\log t}$ vertices has no loose triangle and no independent $t$-set. |
| Stronger triangle exclusion, `eq: triangle def CM LP` | [`Strong`](Challenge.lean#L39) | If $xy,yz,zx$ lie respectively in edges $e,f,g$, one of $x,y,z$ lies in all three. Repeated edges satisfy this condition automatically. [`free_of_strong`](LooseRamsey/Bridge.lean#L24) deduces ordinary loose-triangle-freeness. |

## Interpreting the Ramsey bounds

[`StatementReview.lean`](StatementReview.lean) imports the proved solution.
It assigns a Boolean color to each finite subset of `Fin n` and reads the
color only on $r$-sets. The least order for which every coloring gives a red
loose triangle or a blue $t$-clique is [`number r t`](StatementReview.lean#L32).

* [`upper`](StatementReview.lean#L80) forms the red edge family, applies the
  upper bound and proves that the infimum is attained.
* [`below`](StatementReview.lean#L61) pulls a counterexample on $N$ vertices
  back along an injection from `Fin n` for each $n\le N$. A red loose
  triangle would map to a loose triangle, and a blue clique would map to
  an independent set. Hence every forcing order exceeds $N$.
* [`triples`](StatementReview.lean#L94) combines the two conclusions for
  one common range of $t$. For some $C>0$ and all sufficiently large $t$,

$$2^{-19}\frac{t^{3/2}}{\sqrt{\log t}} < R(C_3,K_t^{(3)}) \le C\frac{t^{3/2}}{\sqrt{\log t}}.$$

[`all_uniformities`](StatementReview.lean#L195) applies the same restriction
argument to Theorem 6.1. It proves that for each $r\ge3$ there exist
$c,C>0$ and $t_0$ such that for every integer $t\ge t_0$ the least forcing
order exists and

$$
c\,\frac{t^{3/2}}{\sqrt{\log t}} < R(C_3,K_t^{(r)}) \le C\,\frac{t^{3/2}}{\sqrt{\log t}}.
$$

[`size_iff`](StatementReview.lean#L111) checks the equivalence between
missing an independent $t$-set and having independence number less than $t$.
[`strong_iff`](StatementReview.lean#L123) checks the distinct-edge convention.
The [fractional-power form](StatementReview.lean#L141) of Theorem 3.1
follows by cubing the desired inequality with $c_r=(1/D_r)^{1/3}$.
The [incidence count](StatementReview.lean#L167) sums the vertex degrees and
gives [Theorem 1.4](StatementReview.lean#L181) with the average written
explicitly as this sum divided by the number of vertices.

These supplementary lemmas use `Solution` and can be checked separately.
The five targets in [`comparator.json`](comparator.json) do not depend on them.

## Upper bound

[Compression](LooseRamsey/Structure.lean#L178) replaces edges while preserving
the absence of loose triangles and the upper bound on the size of independent
sets. The [count of triples](LooseRamsey/Structure.lean#L380) uses a maximal
matching in a link in place of the edge-coloring argument.

In the selection proof, $A$ is the set of available vertices and $I$ is the
disjoint set of selected vertices. Each available vertex $x$ has a positive
weight $w_x$. A constraint $e$ has support $e\cap A$ and label $e\cap I$.
Its weight is the product of $w_x$ over the support. Thus distinct labels on
the same support make separate contributions to the
[energy](LooseRamsey/Selection.lean#L31). Choosing one witness for a pair
affects only the count in [Lemma 3.13](LooseRamsey/Local.lean#L599).

For Lemmas 4.4 and 4.5 the proof computes the two conditional gains in the
potential. [`wdEnergy`](LooseRamsey/Selection.lean#L409) checks the energy
change when a selected vertex can be removed. The
[withdrawal estimate](LooseRamsey/Local.lean#L707) and the
[trial estimate](LooseRamsey/Local.lean#L784) are summed in
[`Short.stopped`](LooseRamsey/Selection.lean#L618). It applies the
[drift inequality](LooseRamsey/Local.lean#L390) to the two sums. Only
their combined gain has to be positive.

The proof of [`state_bound`](LooseRamsey/Selection.lean#L691) chooses a
counterexample minimizing $2|A|+|I|$, then the number of constraints.
Minimality bounds the gain of each branch. The positive average rules out
an active state, and the stopping inequality rules out the remaining case.
This proves the [size estimate](LooseRamsey/Selection.lean#L743) needed
from Proposition 3.14. The Lean proof does not construct the full stopped
process or establish the additional inclusion probabilities (S2) and (S3).

## Lower bound for triples

[`finite_lower`](LooseRamsey/Lower.lean#L1243) uses a field of order $q$
and replaces each point of the affine space by $b$ vertices. For $b\ge8$,
$q\ge4b^3$ and $b\ge1024\log q$, the example has $bq^3$ vertices and no
independent set of size $16bq^2$. Each [edge](LooseRamsey/Lower.lean#L123)
must project to three distinct points of a single line. This restriction
is used in the [triangle argument](LooseRamsey/Lower.lean#L192).

The centers are indexed before the remaining vertices receive their classes.
[`simultaneous`](LooseRamsey/Lower.lean#L523) uses a finite product of the
choices for different lines, even when those lines share vertices. The
counting argument bounds the number of candidate $m$-sets on $n$ vertices
by $n^m$. Finally [`pick_prime`](LooseRamsey/Lower.lean#L1313) and
[`lower_bound`](LooseRamsey/Lower.lean#L1417) pass from field orders to
every sufficiently large $t$.

## Lower bound for every fixed uniformity

The proof of [Theorem 6.1](LooseRamsey/Scales.lean#L171) is unconditional.
It uses variants of the auxiliary arguments in Section 6. The constants
in the intermediate statements differ, so verification of this theorem
does not by itself verify the individual lemmas as printed.

### Edges inside a block

Put $d=12r+23$, $D=s^{2d}$ and $h=s^4$. A block consists of the pairs
$(x,y)$ with $x\in\{0,\ldots,s^2-1\}^d$ and $0\le y<h$.
The [four-prime construction](LooseRamsey/Residues.lean#L149) uses the
same residue condition as Lemma 6.2. The proof in
[`Blocks.lean`](LooseRamsey/Blocks.lean#L308) is deterministic.
Join two vertices in a graph if they have already occurred together in
a chosen edge. No two vertices of the next edge may have a common neighbor
in this graph. This prevents the last edge of a loose triangle.

Let $L=s^6$ and $R=s^{10}L^r$. The proof only uses vertices whose current
graph degree plus $r$ is at most $R$. The degree budget and the four
residue partitions allow successive choices of the $r$ vertices. Double
counting gives an edge contained in at least a fraction $L^{-r}$ of the
remaining independent sets of size at least $(r^4+10)D$. After at most
$2DhL^r$ steps there are none. The
[exponent check](LooseRamsey/LineCount.lean#L11) for the paper's random
deletion argument is separate from this construction.

### The choice on one line

[`Labels.lean`](LooseRamsey/Labels.lean) uses a slightly larger box of
translations. Write $\gamma=(r-1)(r+1)^d(rd+2)$, so that there are
$\gamma Dh$ possible choices of a part and a translation. The proof
uses $K=(2r\gamma+r^4+10)Dh$. A fiber has $B=Dh^2$ vertices, and there
are $M=D^2h$ indices for centers. The
[triangle argument](LooseRamsey/Arrangement.lean#L420) checks the
compatibility of the internal edges and the line edges.

The [center count](LooseRamsey/Centers.lean#L33) uses an injection $e$ of
the indices into the field. On each line the abscissa of center $j$ is
$ae(j)+b$ for uniform field elements $a,b$. All centers on this line
use one common uniform coordinate in their respective fibers. A draw
with $a=0$ gives no line edges. For each prescribed vertex of an $8rK$-set
and each index, at least half the slopes are usable when
$q\ge2(8rKM+1)$. Each usable choice determines the intercept and the
fiber coordinate, and the counted draws are disjoint.

With the centers fixed, disjoint groups of blocks supply the $r-1$
required labels. The larger value of $K$ makes the failure probability
for each group at most $1/(2r)$. The
[one-line estimate](LooseRamsey/LineTest.lean#L150) follows by counting
the joint choices. The proof uses independence between blocks and between
lines. Vertices in a common block on a given line share a translation.

### From lines to the Ramsey bound

The [variance proof](LooseRamsey/Variance.lean#L143) uses commuting
averages along the directions. Averaging a function of mean zero in three
distinct directions gives zero because the directions form a basis.
This yields the same bound as the Fourier argument in the paper.
The [finite construction](LooseRamsey/Construction.lean#L21) combines
the line counts and the union bound. The
[choice of scales](LooseRamsey/Scales.lean#L171) supplies a prime and
integer parameters for each sufficiently large $t$, preserving the
factor $1/\sqrt{\log t}$. The stronger exclusion in Theorem 5.1 remains
a separate assertion for triples.
