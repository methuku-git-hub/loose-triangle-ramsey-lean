module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

namespace Review
/-- A red edge is an r-set assigned the value true. -/
def Red {n : ℕ} (r : ℕ) (color : Finset (Fin n) → Bool) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧ color e = true

/-- Every coloring of the r-sets gives a red loose triangle or a blue t-clique. -/
def Forces (r t n : ℕ) : Prop :=
  ∀ color : Finset (Fin n) → Bool,
    (∃ a b c, Red r color a ∧ Red r color b ∧ Red r color c ∧ Loose a b c) ∨
    ∃ S : Finset (Fin n), S.card = t ∧ ∀ e ⊆ S, e.card = r → color e = false

/-- The least forcing order. Existence in the range of interest is proved below. -/
noncomputable def number (r t : ℕ) : ℕ := sInf {n | Forces r t n}

end Review

/-- Theorem 1.2. Both bounds on the least order forcing a red loose
triangle or a blue clique, for every fixed uniformity at least three. -/
theorem ramsey_bounds (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      IsLeast {n | Review.Forces r t n} (Review.number r t) ∧
      c * ((t:ℝ) * √t / √(log t)) < Review.number r t ∧
      (Review.number r t:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) := by sorry

/-- Theorem 1.3. Edges may have different sizes. -/
theorem independence_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Family W),
      1 < Fintype.card W → Rank H r → Free H →
      ∃ I : Finset W, Indept H I ∧
        c * (Fintype.card W : ℝ) ^ (2 / 3 : ℝ) *
          (log (Fintype.card W)) ^ (1 / 3 : ℝ) ≤ I.card := by sorry

/-- Theorem 3.1. Each vertex probability lies between zero and p. -/
theorem weighted_bound (V : Type) [Fintype V] [DecidableEq V] (H : Family V)
    (un : ∀ e ∈ H, e.card = 3) (fr : Free H) (p : ℝ) (pp : 0 < p) (p1 : p < 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ p) :
    ∃ I : Finset V, Indept H I ∧
      (1/10:ℝ) * ((∑ v, w v) - (∑ e ∈ H, ∏ v ∈ e, w v) / log (1/p)) ≤ I.card := by sorry

/-- Consequence of Theorem 3.1. Three times the number of triples
is the sum of the degrees. -/
theorem degree_bound (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (d : ℝ)
    (hd : 2 ≤ d) (avg : 3*(H.card:ℝ) ≤ Fintype.card V * d)
    (un : ∀ e ∈ H, e.card = 3) (fr : Free H) :
    ∃ I : Finset V, Indept H I ∧ (1/30:ℝ) * Fintype.card V * √(log d/d) ≤ I.card := by sorry

/-- Lemma 3.2. P consists of pairs and contains every pair of
codegree greater than K. -/
theorem selection_bound (V : Type) [Fintype V] [DecidableEq V] (H P : Family V)
    (r K : ℕ) (r3 : 3 ≤ r) (kr : r ≤ K) (ra : Rank H r) (pairs : ∀ e ∈ P, e.card = 2)
    (code : ∀ e : Finset V, e.card = 2 → e ∉ P → (H.filter (e ⊆ ·)).card ≤ K)
    (fr : Free (H ∪ P)) (p : ℝ) (pp : 0 < p) (p1 : p < 1) :
    ∃ I : Finset V, Indept H I ∧
      (1/10:ℝ) * (Fintype.card V * p -
        ((K:ℝ)+2)/(5*log (1/p)) * ∑ e ∈ H, p^e.card) ≤ I.card := by sorry

/-- Lemma 5.1. A vertex has a horizontal vector and a height on
each of two axes. A single axis works for the whole edge. -/
theorem array_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∃ H : Family (Bool → (Fin (12*r) → Fin s) × Fin (s^2)),
        Free H ∧ (∀ e ∈ H, e.card = r ∧ ∃ i : Bool,
          ∀ v ∈ e, ∀ w ∈ e, v ≠ w → (v i).1 = (w i).1 ∧ (v i).2 ≠ (w i).2) ∧
        ∀ S, Indept H S → S.card ≤ (2*(r-1)^2 + 1) * (s^(12*r))^2 := by sorry

/-- The general entropy inequality at the end of Section 3. Edges of
size two are allowed. When q v = 0 its entire summand is zero. -/
theorem entropy_bound (V : Type) [Fintype V] [DecidableEq V] (H P : Family V)
    (r K : ℕ) (r3 : 3 ≤ r) (kr : r ≤ K) (ra : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r)
    (pairs : ∀ e ∈ P, e.card = 2)
    (code : ∀ e : Finset V, e.card = 2 → e ∉ P → (H.filter (e ⊆ ·)).card ≤ K)
    (fr : Free (H ∪ P)) (z q : V → ℝ)
    (hz : ∀ v, 0 < z v ∧ z v ≤ 2 / (((K:ℝ)+2)*K*(r-1:ℝ)))
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (l : ℝ) (hl : 0 < l) :
    ∃ I : Finset V, Indept H I ∧
      (∑ v, q v * (1 + log (z v / q v))) - ((K:ℝ)+2) * (∑ e ∈ H, ∏ v ∈ e, q v)
        ≤ 2*l*I.card + 2*exp (-(l/2))*(∑ v, z v) := by sorry

end LooseRamsey
