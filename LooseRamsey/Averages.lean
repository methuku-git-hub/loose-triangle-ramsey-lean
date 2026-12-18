module

public import LooseRamsey.Chance

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Finite uniform averages and independent point decisions -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
namespace Chance
variable {Ω J V : Type} [Fintype Ω] [Fintype J] [Fintype V]

def Pr (E : Ω → Prop) := prob (uniform Ω) E
def av (f : Ω → ℝ) := ∑ x, uniform Ω x * f x

lemma unn (x : Ω) : 0 ≤ uniform Ω x := by unfold uniform; positivity
lemma pr_nn (E : Ω → Prop) : 0 ≤ Pr E := prob_nonneg unn _
lemma pr_le [Nonempty Ω] (E : Ω → Prop) : Pr E ≤ 1 := prob_le_one unn uniform_sum _
lemma pr_compl [Nonempty Ω] (E : Ω → Prop) : Pr (fun x => ¬ E x) = 1 - Pr E :=
  compl uniform_sum _
lemma pr_congr {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) : Pr A = Pr B :=
  congr_prob _ h
lemma pr_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : Pr A ≤ Pr B :=
  monotone unn h

lemma pr_card (S : Finset Ω) : Pr (fun x => x ∈ S) = (S.card:ℝ) / Fintype.card Ω := by
  rw [Pr,unif_prob,filter_mem_eq_inter,univ_inter]
lemma pr_one [DecidableEq Ω] (x : Ω) : Pr (fun y => y = x) = 1 / Fintype.card Ω := by
  simpa using pr_card ({x} : Finset Ω)

lemma av_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (unn x)
lemma av_const [Nonempty Ω] (a : ℝ) : av (fun _ : Ω => a) = a := by
  rw [av,←sum_mul,uniform_sum,one_mul]
lemma av_add (f g : Ω → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av,mul_add,sum_add_distrib]
lemma av_mul (f : Ω → ℝ) (b : ℝ) : av (fun x => b * f x) = b * av f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma av_if (E : Ω → Prop) [DecidablePred E] :
    av (fun x => if E x then 1 else 0) = Pr E := by
  apply sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [h]

lemma pr_pair (E : J × Ω → Prop) :
    Pr E = av (fun j => Pr (fun x => E (j,x))) := by
  unfold Pr prob av
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : E (j,x)
  · simp [h,uniform,Fintype.card_prod,mul_comm]
  · simp [h]

variable [DecidableEq J]
lemma un_product :
    uniform (J → Ω) = prodWt (fun _ : J => uniform Ω) := by
  funext f
  simp [uniform,prodWt]

lemma av_prod (g : J → Ω → ℝ) :
    av (fun f : J → Ω => ∏ j, g j (f j)) = ∏ j, av (g j) := by
  unfold av
  rw [un_product,Fintype.prod_sum (fun j x => uniform Ω x * g j x)]
  exact sum_congr rfl fun f _ => (prod_mul_distrib).symm

lemma pr_box (E : J → Ω → Prop) :
    Pr (fun f : J → Ω => ∀ j, E j (f j)) = ∏ j, Pr (E j) := by
  unfold Pr
  rw [un_product]
  exact box _ _

lemma pr_box_on [Nonempty Ω] (S : Finset J) (E : J → Ω → Prop) :
    Pr (fun f : J → Ω => ∀ j ∈ S, E j (f j)) = ∏ j ∈ S, Pr (E j) := by
  unfold Pr
  rw [un_product]
  exact box_on _ (fun _ => uniform_sum) _ _

lemma avoid_box [Nonempty Ω] (E : J → Ω → Prop) (z : J → ℝ)
    (lo : ∀ j, z j ≤ Pr (E j)) :
    Pr (fun f : J → Ω => ∀ j, ¬ E j (f j)) ≤ exp (-(∑ j, z j)) := by
  rw [pr_box (fun j x => ¬ E j x),← sum_neg_distrib,exp_sum]
  apply prod_le_prod₀ (fun _ _ => pr_nn _)
  intro j _
  rw [pr_compl]
  linarith only [add_one_le_exp (-z j),lo j]

lemma totals (S : Finset V) (f : V → J) :
    ∑ j, ((S.filter fun x => f x = j).card:ℝ) = S.card := by
  exact_mod_cast (by simpa using sum_card_fiberwise_eq_card_filter S univ f :
    ∑ j, (S.filter fun x => f x = j).card = S.card)

/-- Combine the first coloring on P with a fresh coloring on its complement. -/
def mix (P : Finset J) (u v : J → Ω) (j : J) := if j ∈ P then u j else v j

lemma expose [Nonempty Ω] (P : Finset J) (E : (J → Ω) → Prop) :
    Pr E = av (fun u => Pr (fun v => E (mix P u v))) := by
  let T (a : (J → Ω) × (J → Ω)) := (mix P a.1 a.2,mix P a.2 a.1)
  have inv : Function.Involutive T := by
    intro a
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ P <;> simp [T,mix,h]
  let g := inv.toPerm
  have h : Pr (fun a : (J → Ω) × (J → Ω) => E a.1) =
      Pr (fun a : (J → Ω) × (J → Ω) => E (mix P a.1 a.2)) := by
    symm
    apply Fintype.sum_equiv g
    intro a
    change (if E (mix P a.1 a.2) then uniform _ a else 0) =
      if E (mix P a.1 a.2) then uniform _ (g a) else 0
    rfl
  rw [pr_pair,pr_pair] at h
  have fix (u : J → Ω) : Pr (fun _ : J → Ω => E u) = if E u then 1 else 0 := by
    by_cases k : E u <;> simp [Pr,prob,k,uniform_sum]
  simp_rw [fix] at h
  rw [av_if] at h
  exact h

lemma conditional [Nonempty Ω] (P : Finset J) (E N : (J → Ω) → Prop)
    (c : ℝ) (h : ∀ u, ¬N u → Pr (fun v => E (mix P u v)) ≤ c) :
    Pr E ≤ c + (1-c)*Pr N := by
  rw [expose P E]
  calc
    _ ≤ av (fun u => c + (1-c)*(if N u then 1 else 0)) := by
      apply av_mono
      intro u
      by_cases n : N u
      · rw [ite_eq_left n,mul_one,show c+(1-c)=1 by ring]
        exact pr_le _
      · rw [ite_eq_right n,mul_zero,add_zero]
        exact h _ n
    _ = _ := by rw [av_add,av_const,av_mul,av_if]
end Chance

end Higher
end
