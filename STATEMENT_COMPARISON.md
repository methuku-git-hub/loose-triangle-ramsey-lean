# Comparison of the main theorems with the manuscript

This comparison was prepared by OpenAI Codex for author review. It covers
the eleven declarations in [`Solution.lean`](Solution.lean). It records what
they imply and how the proofs differ from the manuscript.

The source is *Ramsey numbers of loose cycles versus cliques*, by Ayush
Basu, Abhishek Dhawan and Abhishek Methuku, dated 16 December 2026. The
manuscript TeX source has SHA-256
`65aa229381815392360b1618f3add5dd299c44dff9c67b99d1883d4f2c25dabd`.
It is not distributed with the formalisation.

## Statements

A hypergraph on a finite type `V` is a finite set of finite subsets of `V`.
Its vertex set is the whole type, including isolated vertices. A loose
triangle consists of three edges whose pairwise intersections each have
size one and whose common intersection is empty. An independent set is a
set containing no edge.

| Manuscript requirement | Formal representation | Comparison |
| --- | --- | --- |
| Loose triangle, `eq: loose triangle def` | [`Loose` and `Free`](Challenge.lean#L24) | Each pair intersects in one vertex. An empty triple intersection forces the three intersection vertices to be distinct. With edges of size at least three, repeated edges cannot satisfy the pairwise condition. |
| Theorem 1.2, `thm:Ramsey` | [`ramsey_upper`](Solution.lean#L21) | For fixed $r\ge3$, one $C>0$ works for all $t\ge3$. The order $n$ is chosen before the red edge family. A blue clique is an independent set of size exactly $t$. |
| Theorems 1.3 and 3.1, `thm:main` and `thm:main2` | [`independence_bound`](Solution.lean#L31) | The edge sizes can vary from $3$ to $r$. The constant $D$ depends only on $r$. Taking cube roots gives the stated bound with $c_r=D^{-1/3}$. Lean includes $n=2$ and proves a strict inequality. |
| Theorem 1.4, `thm:degree` | [`degree_bound`](Solution.lean#L39) | A single $a>0$ works for all real $d\ge2$. For $n>0$, the sum of the degrees is three times the number of triples. For $n=0$, the bound holds with the empty set. |
| Theorem 10.1, `thm:lower` | [`ramsey_lower`](Solution.lean#L47) | For every sufficiently large integer $t$ the same finite 3-graph has both exclusions and has no independent $t$-set. Its order is at least $2^{-19}t^{3/2}/\sqrt{\log t}$. |
| Theorem 11.1, `thm:all-lower` | [`ramsey_lower_all`](Solution.lean#L62) | For each $r\ge3$ there are $c_r>0$ and $t_0(r)$ such that for every integer $t\ge t_0(r)$ one $r$-graph on at least $c_r t^{3/2}/\sqrt{\log t}$ vertices has no loose triangle and no independent $t$-set. |
| Theorem 1.6, `thm:allcycles` | [`cycle_upper`](Solution.lean#L105) | For every $r\ge3$ and $\ell\ge4$ one constant works for every $t\ge3$. A single order $n$ works for all red $r$-graphs. |
| Theorem 1.7, `thm:cycind` | [`cycle_independence`](Solution.lean#L99) | The constant is positive and depends only on $r,\ell$. The edge sizes can vary between $3$ and $r$. The exponent is $1-1/\ell$. |
| Nontrivial Berge cycle bound, `sec:bergeintro` | [`berge_upper`](Solution.lean#L112) | The upper bound includes $\ell=3$, with exponent $\ell/(\ell-1)$ for every $\ell\ge3$. |
| Theorem 1.8, `thm:girth` | [`girth_transfer`](Solution.lean#L71) | The graph hypothesis is explicit. The two excluded families are handled simultaneously. |
| Graph input preceding Corollary 1.9 | [`graphs_of_large_girth`](Solution.lean#L84) | The density is obtained with constant $1/16$ for every sufficiently large integer $N$. |
| Corollary 1.9, `cor:lower` | [`cycle_lower`](Solution.lean#L91) | Includes the graph construction. The exponent uses real division. |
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
argument to Theorem 11.1. It proves that for each $r\ge3$ there exist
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
The eleven targets in [`comparator.json`](comparator.json) do not depend on them.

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

The proof of [Theorem 11.1](LooseRamsey/Scales.lean#L171) is unconditional.
It uses variants of the auxiliary arguments in Section 11. The constants
in the intermediate statements differ, so verification of this theorem
does not by itself verify the individual lemmas as printed.

### Edges inside a block

Put $d=12r+23$, $D=s^{2d}$ and $h=s^4$. A block consists of the pairs
$(x,y)$ with $x\in\{0,\ldots,s^2-1\}^d$ and $0\le y<h$.
The [four-prime construction](LooseRamsey/Residues.lean#L149) uses the
same residue condition as Lemma 11.2. The proof in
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
factor $1/\sqrt{\log t}$. The stronger exclusion in Theorem 10.1 remains
a separate assertion for triples.

## Longer cycles

### Meaning of the statements

[The cycle predicate](Challenge.lean#L99) uses the selected edges as
vertices of an auxiliary directed graph. Each of the $\ell$ distinct
junctions gives one arc between distinct edges containing it. Taking
a singleton and its complement in the directed cut condition shows
that each edge has at least one outgoing and one incoming arc. Since
there are $\ell$ edges and $\ell$ arcs, both degrees equal one.
The cut condition puts all edges on a single cycle. Conversely,
orienting a cyclic ordering gives these data and satisfies every cut.
For a loose cycle, every intersection must be accounted for by a junction
of the two edges. For $\ell\ge 3$ no two arcs can then have the same
unordered ends. A nontrivial Berge cycle requires an empty common
intersection. [The implication](LooseRamsey/Cycles.lean#L40) is proved in Lean.

For graphs, [the girth condition](Challenge.lean#L119) rules out a
nonempty set of at most $2\ell$ vertices with induced minimum degree
at least two. A cycle of length at most $2\ell$ would be such a set.
Conversely, in such a set a walk that never immediately reverses an edge
must repeat a vertex. Its shortest repeated segment yields a cycle.
[Walk.lean](LooseRamsey/Walk.lean) makes this argument precise.

The lower bounds give an $r$-graph on $N$ vertices with no forbidden
cycle and no independent $t$-set. Coloring exactly its edges red gives a
counterexample on $N$ vertices, and restricting to any smaller order
preserves both exclusions.

### Transfer and graph construction

The graph hypothesis of Theorem 1.8 counts edges by half the sum of degrees.
[Split.lean](LooseRamsey/Split.lean) normalizes the degrees of a bipartite
incidence relation. [StarGirth.lean](LooseRamsey/StarGirth.lean) shows
that a nontrivial Berge cycle in the stars would give a set of at most
$2\ell$ graph vertices inducing minimum degree two. The probability and
parameter estimates in [StarCount.lean](LooseRamsey/StarCount.lean) and
[StarScale.lean](LooseRamsey/StarScale.lean) give the claimed power
$1/(1-\gamma)$ for every sufficiently large integer $t$.

The manuscript invokes the construction of Lazebnik, Ustimenko and Woldar.
The formalisation proves the needed graph bound directly. Put
$k=\lfloor\ell/2\rfloor$ and $u=\lceil\ell/2\rceil$. Each edge comes from
a polynomial matrix of determinant one with rows $(A,B)$ and $(XC,D)$,
where $A(0)=D(0)=1$. Retain $A,D$ modulo $X^{k+1}$, $B$ modulo $X^u$
and $C$ modulo $X^k$. The determinant determines the retained part of $D$.
Normalizing one of the two off-diagonal constants leaves $2k+u-1$ free
coordinates per vertex. Each vertex has at least $q$ neighbors over
the field of order $q$.

A cycle of length $2m$ yields $m$ pairs of nonzero elementary row
operations. For their product $M$, [Word.lean](LooseRamsey/Word.lean)
proves that the polynomial $\mathrm{tr}(M)-2$ has degree $m$.
Returning to the original edge forces $X^{k+u+1}$ to divide it,
by $\mathrm{tr}(M)-2=-\det(M-I)$. This rules out $m\le\ell$.
[Orbit.lean](LooseRamsey/Orbit.lean) verifies the passage from a walk
to these operations, including the choice of starting side.

Let $a=2k+u-1=\lceil3(\ell-1)/2\rceil$. For every sufficiently large $N$,
[DenseGirth.lean](LooseRamsey/DenseGirth.lean) chooses a prime
$N^{1/a}/4\le q\le N^{1/a}/2$. Each copy uses at most $2q^a$ vertices.
Packing whole copies leaves at least half of the $N$ vertices of degree
at least $q$, giving at least $N^{1+1/a}/16$ edges. Substituting
$\gamma=1/a$ in the transfer proves Corollary 1.9.

### Upper bounds for loose cycles and nontrivial Berge cycles

The edges may have any sizes from $3$ to $r$ in the independent-set
theorem. [The reduction](LooseRamsey/ReduceCycle.lean) keeps minimal
sets that can be extended to edges while avoiding a bounded set of
other vertices. It bounds the codegrees of triples and of the pairs
that are absent from the auxiliary graph. [Lifting a path and closing
it](LooseRamsey/Close.lean) rules out the relevant cycles.

The main change to the proof of the selection lemma is the order in
which the steps are chosen. A step is an edge with a specified start.
Its other vertices are called outside vertices. For a positive integer
$b$, a block of starts is either covered by lists with bounded total cost
or supplies enough steps to extend the layer. A listed set $T$ costs
$b^{-|T|}$. For each start, [the local argument](LooseRamsey/Batches.lean)
takes a maximal family, with a cap of $b^2$ on the number of steps using
a given outside vertex. The target at one start is a constant times
$b^2$ for ordinary steps and a constant times $b^3$ for matched steps.

When inserting a step, a previously used outside vertex must be eligible
to repeat on at least one of the two steps. At a failed insertion the
proof counts saturated vertices, light pairs, triples through two used
vertices in large edges, and triangles in the auxiliary graph through
the start. For the triangles, a path of length $\ell-2$ among neighbours
of the start would close to a cycle through it. This bounds the number
of such triangles by a constant times the number of used neighbours.

The [global choice](LooseRamsey/Batches.lean) takes whole families at
distinct starts and forbids reusing an outside pair across starts.
If too few steps are chosen, at least half of the starts remain. A list
of the used pairs and the local lists at these remaining starts gives
[the cover](LooseRamsey/SelectionCosts.lean). Otherwise a common case
is retained. A colouring of the vertices records their positions,
the possible terminals, and eligibility to repeat. On retained steps
a repeated vertex is eligible on both steps. This gives the properties
needed later in the proof without the second sampling of steps in
the manuscript. The constants depend only on $r$ and $\ell$.

[The history of a layer](LooseRamsey/History.lean) records the paths
to its terminals and the lengths forbidden between pairs of terminals.
The [detour argument](LooseRamsey/Detours.lean) and
[pruning](LooseRamsey/Pruning.lean) control the patterns of agreement
on these paths. [The count of distinct terminals](LooseRamsey/Terminals.lean)
and [the extension argument](LooseRamsey/Extension.lean) allow the layer
to grow by a factor of at least $2b^2$ whenever a cover has not been found.
[The final induction](LooseRamsey/UpperCycles.lean) proves the hypotheses
of [the layer count](LooseRamsey/LayerCount.lean) and yields
$\alpha(H)\ge c_{r,\ell} n^{1-1/\ell}$. Choosing an integer order
large enough to force $t$ independent vertices gives Theorem 1.6.

For $\ell\ge4$ the implication from a loose cycle to a nontrivial
Berge cycle gives the same upper bound for the latter family.
[The length-three argument](LooseRamsey/Berge.lean) uses the three
intersection vertices of a loose triangle as junctions and bounds
$1/\sqrt{\log t}$ by $1/\sqrt{\log 3}$ for $t\ge3$.
