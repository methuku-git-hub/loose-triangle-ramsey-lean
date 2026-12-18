module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Set.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Elementary estimates used in the line and block constructions -/
open Finset Real
noncomputable section
namespace Fibers
variable {P : Type} [DecidableEq P]

lemma cut (F : Finset P) (w : P → ℝ) (t b : ℝ) (ht : 0 < t)
    (hw : ∀ x, w x ≤ b) (h : t ≤ ∑ x ∈ F, w x) :
    ∃ A ⊆ F, t ≤ ∑ x ∈ A, w x ∧ ∑ x ∈ A, w x < t+b := by
  let G := F.powerset.filter (fun A => t ≤ ∑ x ∈ A, w x)
  have hF : F ∈ G := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image G Finset.card ⟨F,hF⟩
  obtain ⟨ha,hs⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp ha,hs,?_⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ from by
    intro he
    rw [he,sum_empty] at hs
    exact ht.not_ge hs)
  have lt : ∑ y ∈ A.erase x, w y < t := by
    by_contra! no
    have sub : A.erase x ⊆ F := (erase_subset _ _).trans (mem_powerset.mp ha)
    exact (card_erase_lt_of_mem hx).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr sub,no⟩))
  rw [← sum_erase_add _ _ hx]
  exact add_lt_add_of_lt_of_le lt (hw x)


lemma exp_recip {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1/(z+1) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by linarith) (add_one_le_exp _)

lemma avoid {p : ℝ} (hp : p ≤ 1) (n : ℕ) :
    (1-p)^n ≤ exp (-(n*p)) := by
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _

end Fibers
end
