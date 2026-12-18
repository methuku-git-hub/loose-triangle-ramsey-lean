module

public import LooseRamsey.Averages

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Probability of missing all centers in the first part of a line -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
namespace Chance
variable {V J B P C : Type} [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B]
variable [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C] [DecidableEq B]

/-- There is at most one successful draw per class, and two successes
above the same point would have to come from that same class. -/
lemma center_colors (S : Finset V) (j : V → J) (b : V → B) (p : V → P)
    (key : ∀ x y, p x = p y → j x = j y)
    (one : ∀ x ∈ S, ∀ y ∈ S, j x = j y → b x = b y → x = y)
    (dark : C → Prop) (g : J → B) :
    Pr (fun u : P → C => ∀ x ∈ S, g (j x) = b x → ¬ dark (u (p x))) =
      ∏ i, if g i ∈ (S.filter fun x => j x = i).image b then 1-Pr dark else 1 := by
  let Y := S.filter fun x => g (j x) = b x
  have unique : Set.InjOn j (Y : Set V) := by
    intro x hx y hy eq
    obtain ⟨xs,h1⟩ := mem_filter.mp hx
    obtain ⟨ys,h2⟩ := mem_filter.mp hy
    exact one x xs y ys eq (h1.symm.trans ((congrArg g eq).trans h2))
  have uniq : Set.InjOn p (Y : Set V) := fun x hx y hy eq => unique hx hy (key x y eq)
  have eq : (univ.filter fun i => g i ∈ (S.filter fun x => j x = i).image b) = Y.image j := by
    ext i
    simp only [Y,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,⟨xs,rfl⟩,h⟩
      exact ⟨x,⟨xs,h.symm⟩,rfl⟩
    · rintro ⟨x,⟨xs,h⟩,rfl⟩
      exact ⟨x,⟨xs,rfl⟩,h.symm⟩
  have ev (u : P → C) : (∀ x ∈ S, g (j x) = b x → ¬dark (u (p x))) ↔
      ∀ v ∈ Y.image p, ¬dark (u v) := by
    constructor
    · rintro h v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · exact fun h x xs e => h _ (mem_image_of_mem p (mem_filter.mpr ⟨xs,e⟩))
  rw [pr_congr ev,pr_box_on (Y.image p) (fun _ c => ¬dark c),prod_ite,eq,
    prod_const,prod_const,prod_const,one_pow,mul_one,card_image_of_injOn unique,
    card_image_of_injOn uniq,pr_compl]

lemma one_class (A : Finset B) (d : ℝ) :
    av (fun x => if x ∈ A then 1-d else 1) = 1 - d * (A.card / (Fintype.card B:ℝ)) := by
  have h : (fun x => if x ∈ A then 1-d else 1) =
      fun x => (1:ℝ) + (-d)*(if x ∈ A then 1 else 0) := by
    funext x; split <;> ring
  rw [h,av_add,av_const,av_mul,av_if,pr_card]; ring

theorem center_miss [Fintype V] (S : Finset V) (j : V → J) (b : V → B) (p : V → P)
    (key : ∀ x y, p x = p y → j x = j y)
    (one : ∀ x ∈ S, ∀ y ∈ S, j x = j y → b x = b y → x = y)
    (dark : C → Prop) :
    av (fun g : J → B => Pr (fun u : P → C => ∀ x ∈ S, g (j x) = b x → ¬dark (u (p x)))) ≤
      exp (-(Pr dark * (S.card / (Fintype.card B:ℝ)))) := by
  let A (i : J) := (S.filter fun x => j x = i).image b
  let f (i : J) (x : B) := if x ∈ A i then 1-Pr dark else 1
  have eq (g : J → B) :
      Pr (fun u : P → C => ∀ x ∈ S, g (j x) = b x → ¬dark (u (p x))) =
        ∏ i, f i (g i) := center_colors S j b p key one dark g
  have card (i) : (A i).card = (S.filter fun x => j x = i).card :=
    card_image_of_injOn fun x hx y hy e => one x (mem_filter.mp hx).1 y
      (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  have nc (i) : 0 ≤ av (f i) := sum_nonneg fun x _ => mul_nonneg (unn _)
    (by unfold f; split; exact sub_nonneg.mpr (pr_le dark); norm_num)
  simp_rw [eq]
  rw [av_prod f]
  calc
    _ ≤ ∏ i, exp (-(Pr dark * ((A i).card / (Fintype.card B:ℝ)))) := by
      apply prod_le_prod₀ (fun i _ => nc i)
      intro i _
      rw [show av (f i) = _ from one_class (A i) (Pr dark)]
      exact le_trans (by linarith : 1-Pr dark*((A i).card / (Fintype.card B:ℝ)) ≤
        -(Pr dark*((A i).card / (Fintype.card B:ℝ))) + 1) (add_one_le_exp _)
    _ = _ := by
      simp_rw [card]
      rw [←exp_sum,sum_neg_distrib,←mul_sum]
      simp_rw [div_eq_mul_inv]
      rw [←sum_mul,totals]
end Chance

end Higher
end
