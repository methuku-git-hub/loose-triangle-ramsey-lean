# Ramsey numbers of loose cycles versus cliques in Lean

This repository contains Lean 4 proofs of results from *Ramsey numbers of loose cycles versus cliques* by Ayush Basu, Abhishek Dhawan and Abhishek Methuku.

The Lean proofs cover the matching Ramsey bounds for loose triangles in every fixed uniformity $r\ge 3$, the upper and lower bounds for longer loose cycles, the independent-set bounds, and the Ramsey bounds for nontrivial Berge cycles.

## Paper abstract

An $r$-uniform loose triangle $C_3$ consists of three edges that intersect pairwise in exactly one vertex and have no vertex common to all three.
For graphs, this is the usual triangle, and the Ramsey number $R(C_3,K_t)$ has order of magnitude $t^2/\log t$ by celebrated results of Ajtai, Komlós, and Szemerédi and of Kim.

Kostochka, Mubayi, and Verstraëte proved that $R(C_3,K_t^{(r)})=O_r(t^{3/2})$ for every fixed $r\ge 3$ and showed that this bound is sharp up to a logarithmic factor.
Motivated by the logarithmic saving in the graph case, they conjectured in 2013 that the upper bound could be improved to $o(t^{3/2})$.
This conjecture has since received significant attention and has been reiterated in several papers.
We prove their conjecture and determine the order of magnitude of this Ramsey number by showing that, for every fixed $r\ge 3$,

$$
R(C_3,K_t^{(r)})=\Theta_r\left(\frac{t^{3/2}}{\sqrt{\log t}}\right).
$$

For $\ell\ge 4$, let $C_\ell$ be the $r$-uniform loose cycle obtained by adding $r-2$ new vertices to each edge of a graph cycle of length $\ell$, using distinct vertices for different edges. Kostochka, Mubayi, and Verstraëte conjectured that $R(C_5,K_t^{(r)})=O_r(t^{5/4})$.
Méroueh proved upper bounds of $O(t^{4/3})$ for $r=3$ and $O_r(t^{3/2})$ for $r\ge 4$.
We prove this conjecture and, more generally, show that for every fixed $r\ge 3$ and $\ell\ge 4$,

$$
R(C_\ell,K_t^{(r)})=O_{r,\ell}\left(t^{\ell/(\ell-1)}\right).
$$

This also proves a conjecture of Nie and Verstraëte on nontrivial Berge cycles.
By their lower bound, the result is tight up to a polylogarithmic factor assuming the Erdős girth conjecture.

## Loose triangles

Write $K_t^{(r)}$ for the complete $r$-uniform hypergraph on $t$ vertices.
The Ramsey number $R(C_3,K_t^{(r)})$ is the least $n$ such that every
red/blue coloring of the $r$-subsets of an $n$-element set contains a red
loose triangle or a blue copy of $K_t^{(r)}$.
The [upper bound](Solution.lean#L21) and [lower bound](Solution.lean#L62)
hold for every fixed $r\ge3$. The supplementary theorem
[`all_uniformities`](StatementReview.lean#L195) gives the two bounds
directly for this least integer.

An independent set is a set of vertices containing no edge. Write $\alpha(H)$
for the largest size of such a set in $H$. We also prove the following bounds
for hypergraphs $H$ on $n$ vertices with no loose triangle.

* If every edge has size between $3$ and $r$, then
  $\alpha(H)\ge c_r n^{2/3}(\log n)^{1/3}$ for a constant $c_r>0$ and $n\ge 2$.
* If every edge has size three and the average degree is at most $d$, where
  $d\ge 2$, then $\alpha(H)\ge a n\sqrt{(\log d)/d}$ for an absolute constant
  $a>0$.

All logarithms are natural.

### Exact Lean statements

In the namespace `LooseRamsey`, [`Family V`](Challenge.lean#L20) is a finite
set of finite subsets of `V`. Take the red sets as the edges of `H`.
[`Free H`](Challenge.lean#L28) says that `H` has no loose triangle, and
[`Indept H S`](Challenge.lean#L32) says that `S` is independent. The independent
sets of size $t$ are exactly the blue $t$-cliques.

The [upper bound](Solution.lean#L21) chooses the constant after $r$ and before
$t$, and the order $n$ before the coloring. Lean writes $t^{3/2}$ as `(t:ℝ) * √t`.

```lean
theorem ramsey_upper (r : ℕ) (r3 : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      ∃ n : ℕ, (n:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) ∧
        ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
          ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := ramsey r r3
```

The [lower bound for all uniformities](Solution.lean#L62) gives a finite
$r$-graph with no loose triangle and no independent $t$-set. Both the positive
constant and the threshold for $t$ depend only on $r$.

```lean
theorem ramsey_lower_all (r : ℕ) (r3 : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        c * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = r) ∧ Free H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := Higher.all_r r r3
```

For $r=3$ the [separate construction](Solution.lean#L47) gives the explicit
constant $2^{-19}$ and satisfies a stronger exclusion [`Strong H`](Challenge.lean#L39). Whenever three distinct vertices
$x,y,z$ have their pairs $xy,yz,zx$ in edges $e,f,g$, respectively, at least
one of $x,y,z$ belongs to all three edges.

```lean
theorem ramsey_lower :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        (1 / 2^19 : ℝ) * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = 3) ∧ Free H ∧ Strong H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
    classical
    obtain ⟨t₀,h⟩ := Fibers.lower_bound
    refine ⟨t₀,fun t ht => ?_⟩
    obtain ⟨V,f,hv,ex⟩ := h t ht
    exact ⟨V,f,inferInstance,hv,realize ex⟩
```

The [independence bound](Solution.lean#L31) uses the cubed inequality
$n^2\log n < D_r \lvert I\rvert^3$ for an independent set $I$. In the
[degree bound](Solution.lean#L39), the hypothesis $3\lvert H\rvert\le nd$ counts each
edge once at each of its three vertices.

## Longer cycles

A Berge cycle of length $\ell$ consists of distinct edges $e_1,\ldots,e_\ell$
and distinct vertices $v_i\in e_i\cap e_{i+1}$, with subscripts taken
modulo $\ell$. It is nontrivial if no vertex lies in all its edges.
Write $\mathcal B_\ell^{(r)}$ for the family of nontrivial Berge cycles.
In a loose cycle the displayed intersections are singletons and
nonconsecutive edges are disjoint.

For every fixed $r\ge 3$ and $\ell\ge 4$, [Theorem 1.6](Solution.lean#L105)
gives a constant $C=C(r,\ell)$ such that for every $t\ge 3$,

$$
R(C_\ell,K_t^{(r)})\le C t^{\ell/(\ell-1)}.
$$

In particular, $R(C_5,K_t^{(r)})=O_r(t^{5/4})$. The proof uses
[Theorem 1.7](Solution.lean#L99). Every $n$-vertex hypergraph with
edge sizes between $3$ and $r$ and no loose cycle of length $\ell$ has
an independent set of size at least $c_{r,\ell}n^{1-1/\ell}$.
The [nontrivial Berge cycle bound](Solution.lean#L112) gives
$R(\mathcal B_\ell^{(r)},K_t^{(r)})=O_{r,\ell}(t^{\ell/(\ell-1)})$
for all $\ell\ge 3$.

For the lower bound, let $a=\lceil 3(\ell-1)/2\rceil$ and $\ell\ge 4$.
The [unconditional lower bound](Solution.lean#L91) is

$$
R(C_\ell,K_t^{(r)})\ge R(\mathcal B_\ell^{(r)},K_t^{(r)})
=\Omega_{r,\ell}\left((t/\log t)^{a/(a-1)}\right).
$$

* [Theorem 1.8](Solution.lean#L71) gives exponent $1/(1-\gamma)$
  if, for all large $N$, there is an $N$-vertex graph of girth greater
  than $2\ell$ with at least $cN^{1+\gamma}$ edges, where $0<\gamma<1$ and $c>0$.
* [The graph construction](Solution.lean#L84) proves this hypothesis for
  $\gamma=1/a$ and $c=1/16$. It uses polynomial matrices over finite fields.
* [Corollary 1.9](Solution.lean#L91) combines the two. For every sufficiently
  large $t$ the same $r$-graph avoids both kinds of cycle and has no independent
  set of size $t$.

## Proof entry points

[`Challenge.lean`](Challenge.lean) states the eleven targets independently,
with one intentional `sorry` per target. [`Solution.lean`](Solution.lean)
imports the proofs and supplies all eleven declarations. Comparator checks
the statements and solutions in separate environments.

* [`Structure.lean`](LooseRamsey/Structure.lean#L178) compresses the
  hypergraph and bounds the number of triples using a maximal matching.
* [`Local.lean`](LooseRamsey/Local.lean#L599) proves the counting inequality
  of Lemma 3.13 and the estimates for removing a selected vertex and trying
  a new vertex.
* [`Selection.lean`](LooseRamsey/Selection.lean#L691) uses these estimates to
  prove the independent-set inequality. The proof chooses a smallest
  counterexample and uses the positive average gain to contradict minimality.
* [`Upper.lean`](LooseRamsey/Upper.lean#L94) derives the two independence
  bounds and the Ramsey upper bound.
* [`Lower.lean`](LooseRamsey/Lower.lean#L1243) constructs the 3-graph over
  a finite field and proves that the construction works for every sufficiently
  large target. [`Bridge.lean`](LooseRamsey/Bridge.lean#L42) translates it
  into a finite family of triples and proves both triangle exclusions.
* [`Blocks.lean`](LooseRamsey/Blocks.lean) and
  [`Residues.lean`](LooseRamsey/Residues.lean#L149) construct the edges
  inside each block of a fiber. [`Labels.lean`](LooseRamsey/Labels.lean)
  gives the labels used on each line.
* [`Arrangement.lean`](LooseRamsey/Arrangement.lean#L420) rules out loose
  triangles, including those using both kinds of edges.
  [`Fibers.lean`](LooseRamsey/Fibers.lean) constructs the finite family.
* [`Variance.lean`](LooseRamsey/Variance.lean#L191) bounds the variance
  of line sums. [`Centers.lean`](LooseRamsey/Centers.lean#L33) counts the
  choices of centers and [`Colors.lean`](LooseRamsey/Colors.lean) counts
  the label assignments for [the estimate on one line](LooseRamsey/LineTest.lean#L150).
* [`LineCount.lean`](LooseRamsey/LineCount.lean#L88) combines the choices
  on different lines. [`Construction.lean`](LooseRamsey/Construction.lean#L21)
  proves the finite bound and [`Scales.lean`](LooseRamsey/Scales.lean#L171)
  chooses the parameters for every sufficiently large $t$.

[`StatementReview.lean`](StatementReview.lean) also derives the fractional
powers in the independence bound and counts vertex degrees in the
average-degree bound. These supplementary checks are separate from the
eleven targets listed in [`comparator.json`](comparator.json).
The [statement comparison](STATEMENT_COMPARISON.md) explains the
differences between the written construction and the Lean proof.

The [cycle definitions](Challenge.lean#L99) are independent of the proofs.
The [star construction](LooseRamsey/StarGirth.lean) excludes nontrivial
Berge cycles. [Splitting the vertices](LooseRamsey/Split.lean),
[counting](LooseRamsey/StarCount.lean) and
[choosing the scale](LooseRamsey/StarScale.lean) give the transfer.
For the graph input, [the degree calculation](LooseRamsey/Word.lean)
and [the walk argument](LooseRamsey/Orbit.lean) imply high girth.
[DenseGirth.lean](LooseRamsey/DenseGirth.lean) passes to all large orders.

The proof of the upper bound starts with the [reduction](LooseRamsey/ReduceCycle.lean)
and [block sampling](LooseRamsey/BlockSample.lean).
[Starts](LooseRamsey/Starts.lean) and [batches](LooseRamsey/Batches.lean)
give a deterministic way of choosing steps. The
[selection argument](LooseRamsey/SelectionCosts.lean) gives the cover
alternative and assigns consistent positions to the vertices.
[Counting terminals](LooseRamsey/Terminals.lean), [detours](LooseRamsey/Detours.lean)
and [pruning](LooseRamsey/Pruning.lean) control the next layer.
[Extension](LooseRamsey/Extension.lean#L602) preserves the induction hypotheses.
[The layer count](LooseRamsey/LayerCount.lean#L420) and
[the final proof](LooseRamsey/UpperCycles.lean#L248) give Theorem 1.7.
[The Ramsey deduction](LooseRamsey/LayerCount.lean#L276) gives Theorem 1.6.
The Berge case uses [the cycle implication](LooseRamsey/Cycles.lean)
and [a separate proof for length three](LooseRamsey/Berge.lean).

## Building

The project uses Lean `v4.35.0`, pinned in [`lean-toolchain`](lean-toolchain),
and dependencies pinned in [`lake-manifest.json`](lake-manifest.json).
With [Elan](https://github.com/leanprover/elan) and Git installed, run

```bash
git clone https://github.com/methuku-git-hub/loose-triangle-ramsey-lean.git
cd loose-triangle-ramsey-lean
lake exe cache get
lake build
lake build Challenge Solution
lake comparator
```

The cache command downloads available Mathlib build artifacts. The default
target is `Solution`. The final command uses [`comparator.json`](comparator.json)
and requires a system supporting Comparator's sandbox.

To check the supplementary interpretation after building `Solution`, run

```bash
lake env lean StatementReview.lean
```

## Verification

All eleven proofs were checked locally with Lean. They use only
`propext`, `Classical.choice` and `Quot.sound`. The
[preflight workflow](https://github.com/methuku-git-hub/loose-triangle-ramsey-lean/actions/workflows/palomar.yml)
reports the result for each commit on `main`. A preflight is separate from
registration. The comparison with the manuscript was prepared by an agent
and remains subject to author review.

## Sources and attribution

The mathematical source is *Ramsey numbers of loose cycles versus cliques*
by Ayush Basu, Abhishek Dhawan and Abhishek Methuku, dated 16 December 2026,
Theorems 1.2, 1.3, 1.4, 1.6, 1.7, 1.8, 3.1, 10.1 and 11.1 and Corollary 1.9.
The private TeX source has SHA-256 `65aa229381815392360b1618f3add5dd299c44dff9c67b99d1883d4f2c25dabd`.

Abhishek Methuku directed the formalization and is the responsible maintainer.
OpenAI Codex developed the labeled-constraint and withdrawal arguments and
the construction with fibers. Codex wrote the Lean proofs, including the
polynomial-matrix proof of the graph input, and carried out the
local checks, as disclosed in [`formalization.yaml`](formalization.yaml).

## License and further reading

The repository is licensed under [Apache 2.0](LICENSE). See the
[statement comparison](STATEMENT_COMPARISON.md),
[supplementary Lean check](StatementReview.lean) and
[project metadata](formalization.yaml).
