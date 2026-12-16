# Ramsey numbers of loose triangles versus cliques

A Lean formalization of results in the 16 December 2026 manuscript by **Ayush Basu, Abhishek Dhawan and Abhishek Methuku**.

A loose triangle consists of three edges meeting pairwise in one vertex each, with no vertex common to all three. Write $C_3$ for the loose triangle of uniformity $r$. We prove that for every fixed $r\ge 3$,

$$
R(C_3,K_t^{(r)})=O_r\!\left(\frac{t^{3/2}}{\sqrt{\log t}}\right).
$$

In uniformity three we also prove the matching lower bound, giving

$$
R(C_3,K_t^{(3)})=\Theta\!\left(\frac{t^{3/2}}{\sqrt{\log t}}\right).
$$

All logarithms are natural.

## Statements

[Challenge.lean](Challenge.lean) gives the definitions and all four theorem statements using only Mathlib. Each has a matching proof in [Solution.lean](Solution.lean). A hypergraph is a finite set of finite sets. In a red and blue coloring we take the red sets as edges. The independent sets are exactly the blue cliques. The statements use this characterization directly.

| Declaration in LooseRamsey | Meaning |
| --- | --- |
| `ramsey_upper` | For every integer $r\ge3$ there is $C_r>0$ such that for every integer $t\ge3$ some order $n\le C_r t^{3/2}/\sqrt{\log t}$ forces a loose triangle or an independent $t$-set in every $r$-graph. |
| `independence_bound` | For every $r\ge3$ there is $D_r>0$ such that every loose-triangle-free hypergraph on $n\ge2$ vertices with edge sizes from $3$ to $r$ has an independent set $I$ satisfying $n^2\log n < D_r\lvert I\rvert^3$. Thus the usual multiplicative constant can be taken to be $D_r^{-1/3}$. |
| `degree_bound` | Every loose-triangle-free 3-graph on $n$ vertices with average degree at most $d$, for real $d\ge2$, has an independent set of size at least $a n\sqrt{(\log d)/d}$ for an absolute $a>0$. |
| `ramsey_lower` | For every sufficiently large integer $t$ there is a 3-graph on at least $2^{-19}t^{3/2}/\sqrt{\log t}$ vertices with no loose triangle and no independent $t$-set. It also satisfies the stronger exclusion described below. |

The stronger exclusion says that if the three pairs $xy,yz,zx$ of distinct vertices occur respectively in edges $e,f,g$, then at least one of $x,y,z$ belongs to all three edges. The lower bound asserts both exclusions for the same hypergraph. In the Ramsey lower bound the constructed graph gives a coloring at its own order, and hence the Ramsey number is strictly larger than that order.

## Guide to the proofs

* [Structure](LooseRamsey/Structure.lean) compresses edges while preserving the absence of loose triangles and the upper bound on the independence number. A maximal matching in a link and the two cases for nonexpandable pairs give the required count of triples. The constants need only depend on the rank.
* [Local](LooseRamsey/Local.lean) proves the counting inequality of Lemma 3.13 and the conditional estimates behind Lemmas 4.4 and 4.5. The witness chosen for a pair is used only in counting. All the constraints, including distinct labels on the same support, enter the energy.
* [Selection](LooseRamsey/Selection.lean) verifies the state changes, preservation of certificates, cleanup, trial and withdrawal formulas, and the terminal inequality. The proof takes a counterexample of minimum $2|V|+|I|$, breaking ties by the number of constraints. Here $V$ denotes the available vertices and $I$ the selected ones. If the state is active, the sum of conditional gains over the full list is positive. Some branch then has larger potential and smaller measure, a contradiction. This proves the existence bound directly. The additional inclusion-probability conclusions of Proposition 3.14 are outside the four statements.
* [Upper](LooseRamsey/Upper.lean) chooses the constants and derives the three upper-bound results. The cubed form of the independence bound avoids fractional powers. The proof of the degree estimate also covers bounded $d$.
* [Lower](LooseRamsey/Lower.lean) constructs the fibers over points of a finite affine space, proves the incidence and triangle properties, and counts the choices of centers and classes. Independent choices on intersecting lines are represented by a finite product. The proof allows the crude bound $n^m$ on the number of candidate sets. Bertrand's postulate supplies a prime for every sufficiently large target size.
* [Bridge](LooseRamsey/Bridge.lean) translates the construction into the same finite edge representation as the upper bound and proves the implication from the stronger exclusion to ordinary loose-triangle-freeness.

## Building and checking

The project pins Lean 4.35.0 and Mathlib in the [manifest](lake-manifest.json). From a checkout with elan and git, run

```sh
lake exe cache get
lake build Solution
lake comparator
```

Comparator uses [comparator.json](comparator.json) and a sandbox on supported Linux systems. The configuration requests NanoDa in addition to the Lean kernel. The four intentional proof holes in the independent Challenge are excluded from the Solution build. Each solution theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

Abhishek Methuku directed the formalization and maintains this repository. OpenAI Codex developed mathematical arguments for the manuscript, wrote and adapted the Lean proofs, and ran the local checks. [formalization.yaml](formalization.yaml) records the source, scope, departures from the manuscript and review status. Distributed under [Apache-2.0](LICENSE).
