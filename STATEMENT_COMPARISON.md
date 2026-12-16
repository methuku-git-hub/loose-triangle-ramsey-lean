# Comparison of the main theorems with the manuscript

This comparison was prepared by OpenAI Codex for author review. It covers
the four declarations in [`Solution.lean`](Solution.lean). It records what
they imply and how the proofs differ from the manuscript.

The source is *Ramsey numbers of loose triangles versus cliques*, by Ayush
Basu, Abhishek Dhawan and Abhishek Methuku, dated 16 December 2026. The
manuscript PDF has SHA-256
`399c52a23d9a0afdbc9a2d549418d1759bb930fcb195a8178482e328dc917712`.
The corresponding `Ramsey.tex` has SHA-256
`f05a183896ce14dae6b6583f81478097833b30fe229ddd1af5a6b35112efe1a9`.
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

[`size_iff`](StatementReview.lean#L111) checks the equivalence between
missing an independent $t$-set and having independence number less than $t$.
[`strong_iff`](StatementReview.lean#L123) checks the distinct-edge convention.
The [fractional-power form](StatementReview.lean#L141) of Theorem 3.1
follows by cubing the desired inequality with $c_r=(1/D_r)^{1/3}$.
The [incidence count](StatementReview.lean#L167) sums the vertex degrees and
gives [Theorem 1.4](StatementReview.lean#L181) with the average written
explicitly as this sum divided by the number of vertices.

These supplementary lemmas use `Solution` and can be checked separately.
The four targets in [`comparator.json`](comparator.json) do not depend on them.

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

## Lower bound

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
