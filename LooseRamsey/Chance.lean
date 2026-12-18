module

public import LooseRamsey.Lower

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Finite independent choices -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
namespace Chance
variable {Ω J : Type} [Fintype Ω] [Fintype J]

def prob (w : Ω → ℝ) (E : Ω → Prop) := ∑ x, if E x then w x else 0
def prodWt (w : J → Ω → ℝ) (f : J → Ω) := ∏ j, w j (f j)
def uniform (Ω : Type) [Fintype Ω] (_ : Ω) : ℝ := 1 / (Fintype.card Ω:ℝ)

lemma uniform_sum [Nonempty Ω] : ∑ x, uniform Ω x = 1 := by
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

lemma unif_prob (E : Ω → Prop) [DecidablePred E] :
    prob (uniform Ω) E = ((univ.filter E).card:ℝ) / Fintype.card Ω := by
  unfold prob uniform
  calc
    _ = ∑ _x ∈ univ.filter E, 1 / (Fintype.card Ω:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : E x <;> simp [h]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

lemma monotone {w : Ω → ℝ} (wn : ∀ x, 0 ≤ w x) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    prob w A ≤ prob w B := by
  apply sum_le_sum
  intro x _
  by_cases a : A x
  · simp [a,h x a]
  · simp only [a,ite_false]
    split <;> simp [wn]

lemma compl {w : Ω → ℝ} (norm : ∑ x, w x = 1) (E : Ω → Prop) :
    prob w (fun x => ¬ E x) = 1 - prob w E := by
  rw [eq_sub_iff_add_eq,← norm,prob,prob,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

lemma congr_prob (w : Ω → ℝ) {A B : Ω → Prop} (eq : ∀ x, A x ↔ B x) :
    prob w A = prob w B := congrArg (prob w) (funext fun x => propext (eq x))

lemma box [DecidableEq J] (w : J → Ω → ℝ) (A : J → Ω → Prop) :
    prob (prodWt w) (fun f => ∀ j, A j (f j)) = ∏ j, prob (w j) (A j) := by
  unfold prob prodWt
  rw [Fintype.prod_sum (fun j x => if A j x then w j x else 0)]
  apply sum_congr rfl
  intro f _
  split
  next h => exact prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
  next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

lemma box_on [DecidableEq J] (w : J → Ω → ℝ) (norm : ∀ j, ∑ x, w j x = 1)
    (S : Finset J) (A : J → Ω → Prop) :
    prob (prodWt w) (fun f => ∀ j ∈ S, A j (f j)) = ∏ j ∈ S, prob (w j) (A j) := by
  refine (box w (fun j x => j ∈ S → A j x)).trans ?_
  symm
  apply prod_subset_one_on_sdiff (subset_univ S)
  · intro j hj
    simp [prob,(mem_sdiff.mp hj).2,norm j]
  · intro j hj
    exact congr_prob _ fun _ => by simp [hj]

lemma prob_nonneg {w : Ω → ℝ} (wn : ∀ x, 0 ≤ w x) (A : Ω → Prop) :
    0 ≤ prob w A := sum_nonneg fun x _ => by split; exact wn _; exact le_rfl

lemma prob_le_one {w : Ω → ℝ} (wn : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1) (A : Ω → Prop) :
    prob w A ≤ 1 := by
  rw [←norm]
  exact sum_le_sum fun x _ => by split; exact le_rfl; exact wn _

lemma sum_prob (w : Ω → ℝ) (S : Finset J) (E : J → Ω → Prop) :
    ∑ j ∈ S, prob w (E j) = ∑ x, w x * ((S.filter fun j => E j x).card:ℝ) := by
  unfold prob
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma cover {w : Ω → ℝ} (wn : ∀ x, 0 ≤ w x) (A : Ω → Prop)
    (S : Finset J) (E : J → Ω → Prop) (hit : ∀ x, A x → ∃ j ∈ S, E j x) :
    prob w A ≤ ∑ j ∈ S, prob w (E j) := by
  rw [sum_prob]
  apply sum_le_sum
  intro x _
  split
  next a =>
    obtain ⟨j,hj,h⟩ := hit x a
    apply le_mul_of_one_le_right (wn _)
    exact_mod_cast (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩⟩ :
      1 ≤ (S.filter fun j => E j x).card)
  next => exact mul_nonneg (wn _) (by positivity)

/-- Control the union of the first events and the number of occurrences
of the second events by one first moment. -/
theorem avoid_few {B : Type} [Fintype B] {w : Ω → ℝ}
    (wn : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (S : Finset J) (E : J → Ω → Prop) (T : Finset B) (D : B → Ω → Prop)
    (m : ℕ) (h : (m:ℝ) * (∑ j ∈ S, prob w (E j)) + (∑ b ∈ T, prob w (D b)) < m) :
    ∃ x, (∀ j ∈ S, ¬E j x) ∧ (T.filter fun b => D b x).card < m := by
  by_contra! bad
  rw [sum_prob,sum_prob,mul_sum,←sum_add_distrib] at h
  apply h.not_ge
  calc
    (m:ℝ) = ∑ x, w x * m := by rw [←sum_mul,norm,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      by_cases no : ∀ j ∈ S, ¬ E j x
      · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg (wn x) (by positivity)))
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bad x no)) (wn x))
      push Not at no
      obtain ⟨j,hj,ex⟩ := no
      have cnt : (1:ℝ) ≤ (S.filter fun j => E j x).card := by
        exact_mod_cast (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,ex⟩⟩ : 1 ≤ (S.filter fun j => E j x).card)
      rw [mul_comm (w x) (m:ℝ)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (wn x) cnt)
        (by positivity)) (mul_nonneg (wn x) (by positivity))
end Chance

end Higher
end
