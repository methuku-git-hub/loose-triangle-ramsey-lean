module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Ramsey numbers of loose triangles versus cliques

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
belongs to all three edges. This is the stronger exclusion in Section 5. -/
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

/-- Theorem 5.1. For every sufficiently large t there is a 3-graph of the
indicated order with no loose triangle and no independent t-set.
We also assert the stronger exclusion Strong on that very same hypergraph. -/
theorem ramsey_lower :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        (1 / 2^19 : ℝ) * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = 3) ∧ Free H ∧ Strong H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
  sorry

/-- Theorem 6.1. For each fixed r ≥ 3 we obtain the matching lower bound
for every sufficiently large integer t. Both the positive constant and
the threshold may depend on r. -/
theorem ramsey_lower_all (r : ℕ) (r3 : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        c * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = r) ∧ Free H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
  sorry

end LooseRamsey
