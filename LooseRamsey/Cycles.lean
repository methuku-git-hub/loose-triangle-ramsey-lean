module
public import LooseRamsey.Structure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Real
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V]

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

theorem loose_berge {H : Family V} {l : ℕ} (hl : 3 ≤ l) (h : HasLoose H l) :
    NontrivialBerge H l := by
  classical
  obtain ⟨C,X,a,b,hc,edge⟩ := h
  refine ⟨C,X,a,b,hc,fun v => ?_⟩
  by_contra! bad
  have few : C ⊆ {a v,b v} := by
    intro e he
    obtain ⟨x,xx,m,n⟩ := hc.2.2.2.2 {e} (singleton_subset_iff.mpr he) (singleton_nonempty _)
      (by intro eq; have := hc.2.1; rw [←eq,card_singleton] at this;omega)
    simp at m n
    rcases (edge e he (b x) (hc.2.2.2.1 x xx).2.1 (Ne.symm n) v (bad e he) (bad _ (hc.2.2.2.1 x xx).2.1)).2 with h|h
    · simp [h.1]
    · simp [h.2]
  have z := (card_le_card few).trans (card_insert_le (a v) {b v})
  rw [hc.2.1, card_singleton] at z
  omega

end LooseRamsey
