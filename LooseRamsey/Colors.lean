module

public import LooseRamsey.Labels

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

/- A one-line test. Group choices are made before labels are drawn.
We enlarge the threshold by an r-dependent constant and sum the failure
probabilities over the requested parts. -/
section Groups
variable {V T P : Type} [DecidableEq V] [Fintype P] [DecidableEq P] [DecidableEq T]

def portion (p : V → P) (S : Finset V) (X : Finset P) :=
  S.filter fun v => p v ∈ X

lemma portion_sum (p : V → P) (S : Finset V) (X : Finset P) :
   ∑ j ∈ X, ((S.filter fun v => p v = j).card:ℝ) = (portion p S X).card := by
  rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter];rfl

lemma groups (p : V → P) (S : Finset V) (J : Finset T) (K : ℕ)
    (pos : 0 < K) (bd : ∀ j, (S.filter fun v => p v = j).card ≤ K)
    (size : J.card*(2*K) ≤ S.card) :
    ∃ A : T → Finset V, (∀ i ∈ J, A i ⊆ S ∧ K ≤ (A i).card) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, p x ≠ p y := by
  induction J using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul] at size
    have pk : (0:ℝ) < K := by exact_mod_cast pos
    obtain ⟨X,_,lo,up⟩ := Fibers.cut univ (fun j => ((S.filter fun v => p v = j).card:ℝ))
      K K pk (fun j => Nat.cast_le.mpr (bd j)) (by
        rw [portion_sum];simp only [portion,mem_univ,filter_true]
        exact Nat.cast_le.mpr (by omega))
    rw [portion_sum] at lo up
    let Y := portion p S X
    have a : K ≤ Y.card := Nat.cast_le.mp lo
    have b : Y.card < K+K := by exact_mod_cast up
    have y : Y ⊆ S := filter_subset _ _
    have cut : (S \ Y).card ≥ J.card*(2*K) := by rw [card_sdiff_of_subset y];omega
    have smaller : ∀ j, ((S \ Y).filter fun v => p v = j).card ≤ K := by
      intro j
      apply le_trans _ (bd j)
      exact card_le_card fun x hx => mem_filter.mpr
        ⟨mem_sdiff.mp (mem_filter.mp hx).1 |>.1,(mem_filter.mp hx).2⟩
    obtain ⟨A,m,apart⟩ := ih (S \ Y) smaller cut
    let B (j : T) := if j=i then Y else A j
    have bi : B i = Y := by simp [B]
    have bj (j) (hj : j ∈ J) : B j = A j := by
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      simp [B,ne]
    have dis (j) (hj : j ∈ J) (x) (hx : x ∈ Y) (v) (hv : v ∈ A j) : p x ≠ p v := by
      obtain ⟨s,h⟩ := mem_sdiff.mp ((m j hj).1 hv)
      intro e
      exact h (mem_filter.mpr ⟨s,e ▸ (mem_filter.mp hx).2⟩)
    refine ⟨B,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · rw [h,bi];exact ⟨y,a⟩
      rw [bj _ h];exact ⟨(m j h).1.trans sdiff_subset,(m j h).2⟩
    · intro j hj k hk ne x hx v hv
      rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hk with g|g
      · exact (ne (h.trans g.symm)).elim
      · rw [h,bi] at hx;rw [bj _ g] at hv
        exact dis _ g x hx v hv
      · rw [g,bi] at hv;rw [bj _ h] at hx
        exact (dis _ h v hv x hx).symm
      rw [bj _ g] at hv;rw [bj _ h] at hx
      exact apart _ h _ g ne _ hx _ hv

end Groups
section Colors
variable {V B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

def missing (S : Finset V) (block : V → B) (need : V → C) :=
  univ.filter fun g : B → C => ∀ x ∈ S, g (block x) ≠ need x

lemma misses (S : Finset V) (block : V → B) (need : V → C)
    (inj : ∀ x y, block x = block y → need x = need y → x=y)
    (pos : 0 < Fintype.card C) (a : ℕ) (ap : 0 < a)
    (size : a * Fintype.card C ≤ S.card) :
    a*(missing S block need).card ≤ Fintype.card (B → C) := by
  let Y (b : B) := S.filter fun x => block x = b
  let A (b : B) := (Y b).image need
  have ca (b) : (A b).card = (Y b).card :=
    card_image_of_injOn fun x hx y hy h => inj x y
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  have val : ∑ b, ((A b).card:ℝ) = S.card := by
    simp_rw [ca]
    unfold Y
    rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter];simp
  have sub : missing S block need ⊆ Fintype.piFinset (fun b => univ \ A b) := by
    intro g hg
    apply Fintype.mem_piFinset.mpr
    intro b
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨xS,bx⟩ := mem_filter.mp hx
    exact (mem_filter.mp hg).2 x xS (by rw [bx,e])
  let c := (Fintype.card C:ℝ)
  have cp : 0 < c := by unfold c; exact_mod_cast pos
  have q (b : B) : ((univ \ A b).card:ℝ) ≤ c*exp (-(((A b).card:ℝ)*c⁻¹)) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) cp.le)
    change c - _ ≤ _
    field_simp;linarith
  have mass : (((missing S block need).card:ℝ)) ≤
      (Fintype.card (B → C):ℝ) * exp (-(S.card*c⁻¹)) := by
    apply le_trans (Nat.cast_le.mpr (card_le_card sub))
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => q i))
    rw [prod_mul_distrib,prod_const,card_univ,←exp_sum,sum_neg_distrib,←sum_mul,val,
      Fintype.card_fun,Nat.cast_pow]
  have ss : (a:ℝ) ≤ S.card*c⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ cp]
    unfold c; exact_mod_cast size
  have small : exp (-(S.card*c⁻¹)) ≤ 1/(a:ℝ) := by
    apply (Fibers.exp_recip ((Nat.cast_nonneg a).trans ss)).trans
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have u := mass.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ)<a),mul_comm] at u
  exact_mod_cast u
end Colors
