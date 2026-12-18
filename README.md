# Ramsey numbers of loose triangles versus cliques

**Paper authors** Ayush Basu, Abhishek Dhawan, Bowen Li and Abhishek Methuku.

[Main theorem](Solution.lean#L14) · [Definitions and Ramsey reduction](StatementReview.lean#L22) · [Proof guide](STATEMENT_COMPARISON.md) · [Formalization record](formalization.yaml)

## Paper abstract

An $r$-uniform loose triangle $C_3$ consists of three edges of size $r$ that intersect pairwise in exactly one vertex and have no vertex common to all three.
Write $R(C_3,K_t^{(r)})$ for its Ramsey number versus the $r$-uniform clique on $t$ vertices. For graphs, $C_3$ is the usual triangle, and $R(C_3,K_t)$ has order of magnitude $t^2/\log t$ by celebrated results of Ajtai, Komlós, and Szemerédi and of Kim.

Kostochka, Mubayi, and Verstraëte proved that $R(C_3,K_t^{(r)})=O_r(t^{3/2})$ for every fixed $r\ge3$ and showed that this bound is sharp up to a logarithmic factor.
Motivated by the logarithmic saving in the graph case, they conjectured in 2013 that the upper bound could be improved to $o(t^{3/2})$.
This conjecture has since received significant attention and has been reiterated in several papers.
We prove the conjecture and determine the order of magnitude by showing that

$$
R(C_3,K_t^{(r)})=\Theta_r\left(\frac{t^{3/2}}{\sqrt{\log t}}\right).
$$

## The Lean statements

[Theorem 1.2](Solution.lean#L14) gives both bounds on the least number of vertices for which every red-blue coloring of the $r$-sets contains a red loose triangle or a blue clique on $t$ vertices. The two positive constants and the threshold for $t$ depend only on $r$. All logarithms are natural.

The declarations in [`Solution.lean`](Solution.lean) belong to the namespace `LooseRamsey`.

| Manuscript | Declaration | Content |
| --- | --- | --- |
| Theorem 1.2 | [`ramsey_bounds`](Solution.lean#L14) | The least forcing order and both asymptotic bounds |
| Theorem 1.3 | [`independence_bound`](Solution.lean#L21) | An independent set of size at least $c_r n^{2/3}(\log n)^{1/3}$ for edge sizes from 3 to $r$ |
| Theorem 3.1 | [`weighted_bound`](Solution.lean#L29) | The weighted inequality for triples with coefficient $1/10$ |
| Consequence of Theorem 3.1 | [`degree_bound`](Solution.lean#L38) | The average-degree bound with coefficient $1/30$ |
| Lemma 3.2 | [`selection_bound`](Solution.lean#L46) | The common probability estimate with $a=K+2$ |
| Lemma 5.1 | [`array_bound`](Solution.lean#L70) | Edges in rows or columns with distinct corresponding heights |
| End of Section 3 | [`entropy_bound`](Solution.lean#L92) | The vertex-dependent entropy inequality, allowing edges of size two |

The upper bound uses the entropy maximum, addition and removal of a vertex, and [Claim 3.3](LooseRamsey/Marking.lean#L297). The lower bound uses the [random array construction](LooseRamsey/Blocks.lean#L116) inside each fiber and [Claim 5.2](LooseRamsey/LineTest.lean#L171) on each line. [The final argument](StatementReview.lean#L135) applies both proofs to the same definition of the Ramsey number.

## Checking the proofs

The repository pins Lean 4.35.0 and Mathlib in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json). With Lean installed through Elan, run

```sh
lake exe cache get
lake build Solution
```

To inspect the dependencies of the main theorem, run

```sh
printf 'import Solution\n#print axioms LooseRamsey.ramsey_bounds\n' | lake env lean --stdin
```

The proof uses only `propext`, `Classical.choice` and `Quot.sound`. The seven independent statement templates in [`Challenge.lean`](Challenge.lean) contain the placeholders used by Comparator. No proof imports that file. To build both sides of the comparison, run `lake build Solution Challenge`. The [Comparator configuration](comparator.json) selects all seven declarations and enables NanoDa.

The [proof guide](STATEMENT_COMPARISON.md) records the finite estimates and the differences in implementation. The code is licensed under [Apache 2.0](LICENSE).
