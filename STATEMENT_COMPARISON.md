# From the manuscript to Lean

This guide follows *Ramsey numbers of loose triangles versus cliques* by Ayush Basu, Abhishek Dhawan, Bowen Li and Abhishek Methuku. The supplied TeX file has SHA-256 `80d21ee882145b6007ee68d554f010b7024c50eb4738a267a44d4155f636a320`. All logarithms are natural. The formalization covers the paper's theorems, lemmas and the two claims used in their proofs. The historical discussion and results cited for context are outside its scope.

## Theorem 1.2

A hypergraph on a finite type is a finite set of finite sets. In [the basic definitions](LooseRamsey/Structure.lean#L27), `Loose` requires three singleton pairwise intersections and an empty triple intersection. An independent set contains no edge. The predicate `Free` excludes a loose triangle.

In [StatementReview.lean](StatementReview.lean#L22), a coloring assigns a Boolean value to each subset of $[n]$. Only values on $r$-sets matter. A red edge has value true. The predicate `Forces r t n` requires a red loose triangle or a set of exactly $t$ vertices all of whose $r$-sets are blue. The number $R$ is the infimum of the set of forcing orders. [The main theorem](Solution.lean#L14) proves that $R$ is its least element and that

$$
c\frac{t\sqrt t}{\sqrt{\log t}} < R \le C\frac{t\sqrt t}{\sqrt{\log t}}.
$$

For each integer $r\ge 3$ the constants $c,C>0$ and the threshold are chosen before $t$. The upper bound gives a forcing order. On the lower side, `Review.below` pulls a counterexample back along any injection from $[n]$ into its vertex set. This excludes every smaller forcing order as well. [`Review.all_uniformities`](StatementReview.lean#L135) combines the two arguments.

## Section 3

Let $H$ be the family of original edges and $P$ the family of pairs in Lemma 3.2. For the entropy argument the minimum edge size can be two. [Available.lean](LooseRamsey/Available.lean) records the available vertices $A$, selected vertices $I$ and retained edges $C$. Every retained edge lies in $H\cup P$, is contained in $A\cup I$ and meets $A$ in at least two vertices. Every edge of $H$ contained in $A\cup I$ contains a retained edge. This last condition implies that $I$ is independent. All comparisons preserve these conditions, so one can maximize over this finite collection of triples $(A,I,C)$ without recording the history of replacements.

In [Potential.lean](LooseRamsey/Potential.lean), a vertex in $I$ has effective weight one and an omitted vertex has weight zero. On $A$ the maximum is taken over a closed cube. The entropy term is written as $w(1+\log z_v)-w\log w$, continuous at zero. Here $0<z_v\le b$ and $b=2/(aK(r-1))$ in the general inequality. Maximizing one coordinate forces $w_v=z_v e^{-D_v}>0$. Replacing the edges through an available pair bounds their total weight.

[Addition.lean](LooseRamsey/Addition.lean) compares both outcomes for a vertex. [Removal.lean](LooseRamsey/Removal.lean) removes a selected vertex and changes the weights of its neighbors in $P$ simultaneously. A surviving edge contains at most one changed vertex. This makes the change in its product exactly linear in the changed coordinate.

For [Claim 3.3](LooseRamsey/Marking.lean#L297), Lean counts all admissible witnesses and uses ordered pairs in the double count. The error at $x$ is $a$ times `mistake`. The quantity `squareGain` is $w_v\delta_{sv}^2$, so summing it over $v$ gives $2B_s$. The statement `Fixed.marking_bound` multiplies both sides of the claim by two. Combining it with the removal estimate gives `Fixed.errors`.

[Selection.lean](LooseRamsey/Selection.lean) first proves the estimate for individual $z_v$ and $q_v$ on an arbitrary subset. [`entropy_bound`](Solution.lean#L92) takes the whole vertex set and $L=\lambda/2$. Specializing to a common scale gives the large-$L$ part of Lemma 3.2. For small $L$ the proof uses thinning. [Rounding.lean](LooseRamsey/Rounding.lean) realizes the expectation inequalities by fixing one coordinate at a time. Extending pairs of codegree at least four to triples and applying the induced-set estimate proves Theorem 3.1. Substituting $p=\tfrac12\sqrt{(\log d)/d}$ gives the stated degree bound whenever $d\ge 2$ and $3|H|\le nd$.

## Section 4 and Theorem 1.3

[Structure.lean](LooseRamsey/Structure.lean) replaces edges by minimal expandable sets. It uses the convenient upper bound $K=(2r+1)^r$ for the remaining pair codegrees. A maximal matching gives the triple count with constant $3K$. Writing $u=\alpha(H)$, the two bounds are $3Knu$ triples and $Kn^2$ edges in total.

[Upper.lean](LooseRamsey/Upper.lean) tests the common probability estimate at $p=20u/n$ under the assumption that the desired bound fails. It proves $n^2\log n<D_r u^3$ with $D_r>0$. [`Review.independence`](StatementReview.lean#L109) takes real powers to recover the exponents $2/3$ and $1/3$ for all $n\ge 2$. Edges can have any size from three to $r$.

## Section 5

Put $d=12r$, $M=s^d$, $h=s^4$ and $B=M^2h$. A vertex of [the array](LooseRamsey/Grid.lean) has two coordinates, each a vector in $[s]^d$ and a height in $[s^2]$. In [Lemma 5.1](Solution.lean#L70), the Boolean index chooses one axis for the entire edge. Its vectors are constant on that axis and the corresponding heights are pairwise distinct.

[GridCount.lean](LooseRamsey/GridCount.lean) counts starts in rows and columns where excluding any $r-1$ heights leaves at least $M$ choices. Every set of at least $2(r-1)^2M^2$ vertices contains at least $M^{r+1}/(2r^r)$ allowed sets. This weaker numerical estimate suffices for the paper's sampling probability $s/M^{r-1}$. [GridTriangles.lean](LooseRamsey/GridTriangles.lean) counts possible triangles. [Alteration.lean](LooseRamsey/Alteration.lean) uses a single first-moment estimate for missed sets and triangles and deletes an edge from each triangle. [`Higher.internal`](LooseRamsey/Blocks.lean#L116) proves the bound $(2(r-1)^2+1)M^2$ and supplies the actual internal hypergraph used below.

[Arrangement.lean](LooseRamsey/Arrangement.lean) treats the lines and the integer labels with two sums of squares. [Fibers.lean](LooseRamsey/Fibers.lean) puts $h$ copies of the array over each point, chooses a color per point on a line and translates each copy within a finite box containing all required shifts. It proves the exclusion of triangles involving internal and external edges. The fiber has size $F=Bh$ and each line has $J=BM^2$ possible center indices.

[Chance.lean](LooseRamsey/Chance.lean) and [Averages.lean](LooseRamsey/Averages.lean) evaluate finite product probabilities. Each center index has $\lfloor q/J\rfloor+1$ slots, with unused slots producing no center. The total number of slots is at most $2q$. [Centers.lean](LooseRamsey/Centers.lean) and [Colors.lean](LooseRamsey/Colors.lean) bound the chances of finding a center and completing the edge. For a set respecting the bound in each fiber, [Claim 5.2](LooseRamsey/LineTest.lean#L171) gives the probability bound $\exp(-Jk/(8rqF))$ when $k$ vertices lie above the line and $k$ exceeds the specified threshold.

[Construction.lean](LooseRamsey/Construction.lean) sums the incidences on these lines, multiplies the line estimates, and takes a union bound over all sets of the target size $m$. [Scales.lean](LooseRamsey/Scales.lean) chooses $s$ from $s^{2d-4}\ge128r\log t$ and uses Bertrand's postulate to find a prime field order $q$ with $m\le t\le8m$. This supplies a counterexample for every sufficiently large integer $t$. The construction uses $J/F=B^3/F^2=s^{2d-4}$, as in the paper.
