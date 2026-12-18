module

public import LooseRamsey.Fibers
public import LooseRamsey.Averages

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Completing an edge with a prescribed center -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Directions Chance
variable {F : Type} [Field F] [Fintype F] {s d r : ℕ}

namespace Chance
variable {V J B : Type} [Fintype V] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Nonempty B]

lemma pair_fixed (x : J) (E : B → Prop) :
    Pr (fun w : J × B => w.1 = x ∧ E w.2) = 1 / (Fintype.card J:ℝ) * Pr E := by
  rw [pr_pair]
  unfold av
  rw [sum_eq_single_of_mem x (mem_univ _) (by
    intro j _ ne; simp [ne,Pr,prob])]
  simp [uniform]

/-- Distinct vertices in a copy require distinct translations.
Choices in different copies are independent. -/
lemma translated (S : Finset V) (j : V → J) (b : V → B)
    (one : ∀ x ∈ S, ∀ y ∈ S, j x = j y → b x = b y → x = y) :
    S.card / ((Fintype.card B:ℝ)+S.card) ≤
      Pr (fun g : J → B => ∃ x ∈ S, g (j x) = b x) := by
  let E (i : J) (a : B) := a ∈ (S.filter fun x => j x = i).image b
  let z (i : J) := ((S.filter fun x => j x = i).card:ℝ) / Fintype.card B
  have val (i : J) : z i ≤ Pr (E i) := by
    have inj : Set.InjOn b (↑(S.filter fun x => j x = i) : Set V) :=
      fun x hx y hy e => one x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
    unfold E
    rw [pr_card,card_image_of_injOn inj]
  have eq : (∑ i, z i) = (S.card:ℝ) / Fintype.card B := by
    simp only [z,div_eq_mul_inv,←sum_mul,totals]
  have h := avoid_box E z val
  rw [eq] at h
  let A (g : J → B) := ∃ x ∈ S, g (j x) = b x
  have le : 1 - Pr A ≤ exp (-(S.card / (Fintype.card B:ℝ))) := by
    rw [←pr_compl]
    apply le_trans _ h
    apply pr_mono
    intro g no i hi
    obtain ⟨x,hx,m⟩ := mem_image.mp hi
    exact no ⟨x,(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2,m]⟩
  have k := le.trans (Fibers.exp_recip (by positivity))
  have eq' : (1:ℝ)/(S.card/(Fintype.card B:ℝ)+1) =
      1 - S.card/((Fintype.card B:ℝ)+S.card) := by field_simp;ring
  rw [eq'] at k
  change _ ≤ Pr A
  linarith only [k]
end Chance

lemma color_card (r3 : 3 ≤ r) : Fintype.card (Option (I r)) = r := by
  rw [Fintype.card_option,Fintype.card_fin];omega

variable [NeZero s]
lemma dark_prob (r3 : 3 ≤ r) :
    Pr (fun u : Paint s d r => u.1 = none) = 1/(r:ℝ) := by
  have h := pair_fixed (B:=Fin (s^4) → Shift s d r) (none : Option (I r)) (fun _ => True)
  rw [color_card r3] at h
  simpa only [and_true,show Pr (fun _ : Fin (s^4) → Shift s d r => True) = 1 by
    simp [Pr,prob,uniform_sum],mul_one] using h

lemma point_success (r3 : 3 ≤ r) (j : Ix s d) (i : I r)
    (S : Finset (Vert F s d)) (z : Point F) (atZ : ∀ x ∈ S, x.1 = z)
    (small : S.card ≤ cost r * pop s d * s^4) :
    (S.card:ℝ) / bound s d r ≤
      Pr (fun u : Paint s d r => ∃ x ∈ S, supplies u j i x.2) := by
  let A (g : Fin (s^4) → Shift s d r) := ∃ x ∈ S, g x.2.1 = ticket j i x.2.2
  have c : S.card / ((Fintype.card (Shift s d r):ℝ)+S.card) ≤ Pr A := by
    apply translated S (fun x => x.2.1) (fun x => ticket j i x.2.2)
    intro x hx y hy eq m
    exact Prod.ext ((atZ _ hx).trans (atZ _ hy).symm) (Prod.ext eq (ticket_inj j i m))
  have rp : 0 < r := by omega
  have step : r * (Fintype.card (Shift s d r)+S.card) ≤ bound s d r := by
    rw [cardShift]
    apply (Nat.mul_le_mul_left r (Nat.add_le_add_left small _)).trans
    unfold bound mult
    exact le_of_eq (by ring)
  calc
    _ ≤ (S.card:ℝ) / ((r:ℝ)*(Fintype.card (Shift s d r)+S.card:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast step)
    _ = (1/(r:ℝ)) * (S.card / ((Fintype.card (Shift s d r):ℝ)+S.card)) := by field_simp
    _ ≤ (1/(r:ℝ)) * Pr A := mul_le_mul_of_nonneg_left c (by positivity)
    _ = Pr (fun u : Paint s d r => u.1 = some i ∧ A u.2) := by
      rw [pair_fixed,color_card r3]
    _ ≤ _ := by
      apply pr_mono
      rintro u ⟨col,x,xs,h⟩
      exact ⟨x,xs,col,h⟩

lemma miss_color (r3 : 3 ≤ r) (j : Ix s d) (i : I r) (Y : Finset (Vert F s d))
    (small : ∀ z, (Y.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4) :
    Pr (fun u : Palette F s d r => ∀ x ∈ Y, ¬supplies (u x.1) j i x.2) ≤
      exp (-(Y.card/(bound s d r:ℝ))) := by
  let S (z : Point F) := Y.filter fun v => v.1 = z
  let E (z : Point F) (a : Paint s d r) := ∃ x ∈ S z, supplies a j i x.2
  have k := avoid_box E (fun z => (S z).card / (bound s d r:ℝ))
    (fun z => point_success r3 j i _ z (fun _ h => (mem_filter.mp h).2) (small z))
  have sum : (∑ z, (S z).card / (bound s d r:ℝ)) = Y.card / (bound s d r:ℝ) := by
    simp only [S,div_eq_mul_inv,←sum_mul,totals]
  rw [sum] at k
  apply le_trans _ k
  apply pr_mono
  rintro u no z ⟨x,hx,h⟩
  exact no x (mem_filter.mp hx).1 (by rw [(mem_filter.mp hx).2]; exact h)

end Higher
end
