module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Ramsey numbers of loose cycles versus cliques

This file states the results independently of the proofs. All logarithms are natural.
In a coloring, H consists of the red edges. An independent t-set in H is a blue clique.
The real number t^(3/2) is written t * √t.
-/

namespace LooseRamsey
open Real
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A finite family of edges with no multiplicities. -/
abbrev Family (V : Type) := Finset (Finset V)

/-- Each pair meets exactly once and there is no common vertex.
For edges of size at least three these conditions force the edges to be distinct. -/
def Loose (a b c : Finset V) : Prop :=
  (a ∩ b).card = 1 ∧ (a ∩ c).card = 1 ∧ (b ∩ c).card = 1 ∧ a ∩ b ∩ c = ∅

/-- No loose triangle occurs among the edges. -/
def Free (H : Family V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ¬ Loose a b c

/-- A set containing no edge. -/
def Indept (H : Family V) (I : Finset V) : Prop := ∀ e ∈ H, ¬ e ⊆ I

/-- Edges have sizes between three and r inclusive. -/
def Rank (H : Family V) (r : ℕ) : Prop := ∀ e ∈ H, 3 ≤ e.card ∧ e.card ≤ r

/-- Whenever three pairs xy, yz, zx lie in three edges, one of x, y, z
belongs to all three edges. This is the stronger exclusion in Section 10. -/
def Strong (G : Family V) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, ∀ g ∈ G, ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
    x ∈ e → y ∈ e → y ∈ f → z ∈ f → z ∈ g → x ∈ g →
    ∃ w ∈ ({x,y,z} : Finset V), w ∈ e ∧ w ∈ f ∧ w ∈ g

/-- Theorem 1.2. For each r ≥ 3 the Ramsey number is at most a constant
depending only on r times t^(3/2) / √(log t), for all t ≥ 3. -/
theorem ramsey_upper (r : ℕ) (r3 : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      ∃ n : ℕ, (n:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) ∧
        ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
          ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := by
  sorry

/-- Theorems 1.3 and 3.1. A loose-triangle-free hypergraph with edge sizes
from 3 to r has an independent set of size at least a positive constant
times n^(2/3) (log n)^(1/3). We cube the inequality and use D for the
reciprocal of the cubed constant. The proof works from n = 2 onwards. -/
theorem independence_bound (r : ℕ) (r3 : 3 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      1 < Fintype.card V → Rank H r → Free H →
      ∃ I : Finset V, Indept H I ∧
        (Fintype.card V:ℝ)^2 * log (Fintype.card V) < D * (I.card:ℝ)^3 := by
  sorry

/-- Theorem 1.4. For a 3-graph the condition 3 |H| ≤ n d bounds the average
degree by d. There is one absolute constant for all d ≥ 2. -/
theorem degree_bound :
    ∃ a : ℝ, 0 < a ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (d : ℝ),
      2 ≤ d → 3 * (H.card:ℝ) ≤ Fintype.card V * d → (∀ e ∈ H, e.card = 3) → Free H →
      ∃ I : Finset V, Indept H I ∧ a * Fintype.card V * √(log d / d) ≤ I.card := by
  sorry

/-- Theorem 10.1. For every sufficiently large t there is a 3-graph of the
indicated order with no loose triangle and no independent t-set.
We also assert the stronger exclusion Strong on that very same hypergraph. -/
theorem ramsey_lower :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        (1 / 2^19 : ℝ) * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = 3) ∧ Free H ∧ Strong H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
  sorry

/-- Theorem 11.1. For each fixed r ≥ 3 we obtain the matching lower bound
for every sufficiently large integer t. Both the positive constant and
the threshold may depend on r. -/
theorem ramsey_lower_all (r : ℕ) (r3 : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        c * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = r) ∧ Free H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
  sorry


/-- An oriented Berge cycle. Each x in X gives an arc from a x to b x.
The directed cut condition says the arcs connect the edges in a single cycle.
Indeed each singleton has an outgoing and an incoming arc and there are
as many arcs as edges. -/
def Circuit (H : Family V) (l : ℕ) (C : Family V) (X : Finset V)
    (a b : V → Finset V) : Prop :=
  C ⊆ H ∧ C.card = l ∧ X.card = l ∧
  (∀ x ∈ X, a x ∈ C ∧ b x ∈ C ∧ a x ≠ b x ∧ x ∈ a x ∧ x ∈ b x) ∧
  ∀ T : Family V, T ⊆ C → T.Nonempty → T ≠ C → ∃ x ∈ X, a x ∈ T ∧ b x ∉ T

/-- A Berge cycle with no vertex common to all its edges. -/
def NontrivialBerge (H : Family V) (l : ℕ) : Prop :=
  ∃ C X a b, Circuit H l C X a b ∧ ∀ v : V, ∃ e ∈ C, v ∉ e

/-- All intersections are exactly those supplied by the junctions. -/
def HasLoose (H : Family V) (l : ℕ) : Prop :=
  ∃ C X a b, Circuit H l C X a b ∧
    ∀ e ∈ C, ∀ f ∈ C, e ≠ f → ∀ x ∈ e, x ∈ f →
      x ∈ X ∧ ((a x = e ∧ b x = f) ∨ (a x = f ∧ b x = e))

/-- A loopless symmetric graph in neighborhood form. The girth exceeds k
iff every nonempty set of at most k vertices induces a vertex of degree
at most one. A shortest cycle witnesses failure in one direction. In the
other, an endpoint of a longest simple path has a second neighbor on it. -/
def GirthAbove (G : V → Finset V) (k : ℕ) : Prop :=
  (∀ u, u ∉ G u) ∧ (∀ u v, v ∈ G u ↔ u ∈ G v) ∧
  ∀ S : Finset V, S.Nonempty → S.card ≤ k → ∃ v ∈ S, (G v ∩ S).card ≤ 1

/-- Theorem 1.8. The graph-density assumption is quantified over all
sufficiently large vertex counts. The two exclusions hold simultaneously. -/
theorem girth_transfer (r l : ℕ) (g c : ℝ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) (g0 : 0 < g) (g1 : g < 1)
    (hc : 0 < c)
    (graphs : ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*c*(N:ℝ)^((1:ℝ)+g) ≤ ∑ v, ((G v).card:ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, a * ((t:ℝ)/log t)^((1:ℝ)/(1-g)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := by
  sorry

/-- Graph input to Corollary 1.9. The integer a is the ceiling of
3(l-1)/2. The sum of the degrees counts each edge twice. -/
theorem graphs_of_large_girth (l a : ℕ) (hl : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*(1/16:ℝ)*(N:ℝ)^((1:ℝ)+1/(a:ℝ)) ≤ ∑ v, ((G v).card:ℝ) := by
  sorry

/-- Corollary 1.9. The lower bound is unconditional for every fixed
uniformity r at least three and every fixed length l at least four. -/
theorem cycle_lower (r l a : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, c * ((t:ℝ)/log t)^((a:ℝ)/(a-1:ℝ)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := by
  sorry

/-- Theorem 1.7. Mixed edge sizes from three to r are permitted. -/
theorem cycle_independence (r l : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      Rank H r → ¬HasLoose H l → ∃ I : Finset V, Indept H I ∧
        c*(Fintype.card V:ℝ)^((1:ℝ)-1/l) ≤ I.card := by
  sorry

/-- Theorem 1.6. The constant may depend on r and l, and works for every t ≥ 3. -/
theorem cycle_upper (r l : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((l:ℝ)/(l-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬HasLoose H l →
        ∃ S : Finset (Fin n), S.card = t ∧ Indept H S :=by
  sorry

/-- The upper bound for nontrivial Berge cycles, including length three. -/
theorem berge_upper (r l : ℕ) (r3 : 3 ≤ r) (l3 : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((l:ℝ)/(l-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬NontrivialBerge H l →
        ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := by
  sorry

end LooseRamsey
