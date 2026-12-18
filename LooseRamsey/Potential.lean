module

public import LooseRamsey.Available
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # The entropy maximum and the bound on pair weights -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}


def h (b x : ℝ) := x * (1 + log b) - x * log x
def phi (zeta : V → ℝ) (L a : ℝ) (A I : Finset V) (C : Family V) (w : V → ℝ) :=
  2*L*I.card + ∑ v ∈ A, h (zeta v) (w v) - a * pen w A C

lemma tilt_eq {D : ℝ} (hb : 0 < b) :
    h b (b * exp (-D)) - D * (b * exp (-D)) = b * exp (-D) := by
  rw [h,log_mul hb.ne' (exp_pos _).ne',log_exp]
  ring

lemma tilt_strict {D u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (ne : u ≠ b * exp (-D)) :
    h b u - D*u < b * exp (-D) := by
  rcases hu.eq_or_lt with rfl|pos
  · simpa [h] using mul_pos hb (exp_pos (-D))
  have n : b * exp (-D) / u ≠ 1 := fun e => ne ((div_eq_one_iff_eq pos.ne').mp e).symm
  have k := log_lt_sub_one_of_pos (by positivity : 0 < b * exp (-D) / u) n
  rw [log_div (by positivity) pos.ne',log_mul hb.ne' (exp_pos _).ne',log_exp] at k
  have z := mul_lt_mul_of_pos_right k pos
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at z
  unfold h
  linarith only [z]

lemma tilt {D u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) : h b u - D*u ≤ b * exp (-D) := by
  by_cases eq : u = b * exp (-D)
  · rw [eq,tilt_eq hb]
  exact (tilt_strict hb hu eq).le

/-- U is the vertex set on which the common probability is used. We
allow zero on A while maximizing on a compact cube. Stationarity will
force the coordinates on A to be positive. -/
structure Best (H P : Family V) (U : Finset V) (zeta : V → ℝ) (L a : ℝ) (A I : Finset V)
    (C : Family V) (w : V → ℝ) : Prop where
  legal : Legal H P A I C
  sub : A ⊆ U
  nn : 0 ≤ w
  le : w ≤ 1
  opt : ∀ (B J : Finset V) (F : Family V) (u : V → ℝ), Legal H P B J F → B ⊆ U →
    0 ≤ u → u ≤ 1 → phi zeta L a B J F u ≤ phi zeta L a A I C w

lemma best_exists (H P : Family V) (U : Finset V) (zeta : V → ℝ) (L a : ℝ) (ra : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r) :
    ∃ A I C w, Best H P U zeta L a A I C w := by
  let T := Finset V × Finset V × Family V
  let score (z : T) := phi zeta L a z.1 z.2.1 z.2.2
  have con (z : T) : Continuous (score z) := by
    apply Continuous.sub
    · apply continuous_const.add
      apply continuous_finsetSum
      intro v _
      exact ((continuous_apply v).mul continuous_const).sub
        (continuous_mul_log.comp (continuous_apply v))
    · apply continuous_const.mul
      apply continuous_finsetSum
      exact fun e _ => continuous_finsetProd _ (fun v _ => continuous_apply v)
  have mx (z : T) : ∃ u ∈ Set.Icc (0 : V → ℝ) 1, IsMaxOn (score z) (Set.Icc (0 : V → ℝ) 1) u :=
    isCompact_Icc.exists_isMaxOn ⟨0,le_refl _,zero_le_one⟩ (con z).continuousOn
  choose u hu using mx
  let S := (univ : Finset T).filter fun z => Legal H P z.1 z.2.1 z.2.2 ∧ z.1 ⊆ U
  have em : Legal H P ∅ ∅ ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,?_⟩
    intro e he sub
    have c := card_le_card sub
    simp only [union_empty,card_empty] at c
    have := (ra e he).1
    omega
  have ne : S.Nonempty := ⟨(∅,∅,∅),mem_filter.mpr ⟨mem_univ _,em,empty_subset _⟩⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image S (fun j => score j (u j)) ne
  obtain ⟨lg,sub⟩ := (mem_filter.mp hz).2
  refine ⟨z.1,z.2.1,z.2.2,u z,lg,sub,(hu z).1.1,(hu z).1.2,?_⟩
  intro B J F v hf hB lo hi
  exact ((hu (B,J,F)).2 (show v ∈ Set.Icc (0 : V → ℝ) 1 from ⟨lo,hi⟩)).trans
    (maxz (B,J,F) (mem_filter.mpr ⟨mem_univ _,hf,hB⟩))

lemma Best.stationary (o : Best H P U zeta L a A I C w)
    {x : V} (hb : 0 < zeta x) (b1 : zeta x ≤ 1) (ha : 0 ≤ a) (hx : x ∈ A) :
    w x = zeta x * exp (-(a * rate w A C x)) := by
  let D := a * rate w A C x
  let z := zeta x * exp (-D)
  have dn : 0 ≤ D := mul_nonneg ha (rate_nn o.nn _ _ _)
  have zp : 0 < z := mul_pos hb (exp_pos _)
  have z1 : z ≤ 1 := (mul_le_of_le_one_right hb.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr dn))).trans b1
  let u (v : V) := if v = x then z else w v
  have same (v : V) (hv : v ∉ ({x} : Finset V)) : u v = w v := ite_eq_right (mt mem_singleton.mpr hv)
  have cmp := o.opt A I C u o.legal o.sub (fun v => by
    change 0 ≤ u v; unfold u; split; exact zp.le; exact o.nn v)
    (fun v => by change u v ≤ 1; unfold u; split; exact z1; exact o.le v)
  have sum := change_sum (singleton_subset_iff.mpr hx) same (fun v => h (zeta v))
  have en := pen_diff (C:=C) (singleton_subset_iff.mpr hx) same
    (fun e _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
  simp only [sum_singleton,show u x = z from ite_eq_left rfl] at sum en
  unfold phi at cmp
  by_contra ne
  have lt : h (zeta x) (w x) - D*w x < z := tilt_strict hb (o.nn x) ne
  have eq : h (zeta x) z - D*z = z := tilt_eq hb
  unfold D at lt eq
  linarith only [lt,eq,cmp,sum,congrArg (a * ·) en]

structure Fixed (H P : Family V) (U : Finset V) (r K : ℕ) (zeta : V → ℝ) (b L a : ℝ)
    (A I : Finset V) (C : Family V) (w : V → ℝ) : Prop extends Best H P U zeta L a A I C w where
  allowed : Permitted H P r K
  apos : 0 < a
  value : a = K + 2
  bpos : 0 < b
  b1 : b ≤ 1
  pos : ∀ x, 0 < zeta x
  bound : ∀ x, zeta x ≤ b
  small : a * K * b * (r - 1 : ℝ) ≤ 2

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w)
include o

lemma stat {x : V} (hx : x ∈ A) : w x = zeta x * exp (-(a * rate w A C x)) :=
  o.toBest.stationary (o.pos x) ((o.bound x).trans o.b1) o.apos.le hx

lemma cap {x : V} (hx : x ∈ A) : w x ≤ b := by
  rw [o.stat hx]
  apply le_trans _ (o.bound x)
  exact mul_le_of_le_one_right (o.pos x).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg o.apos.le (rate_nn o.nn _ _ _))))

lemma entropy {x : V} (hx : x ∈ A) :
    h (zeta x) (w x) = w x + a * pen w A (inc C x) := by
  have eq := tilt_eq (D:=a * rate w A C x) (o.pos x)
  rw [← o.stat hx] at eq
  rw [← dec_rate hx]
  linarith only [eq]

lemma pairCap {x y : V} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    pen w A (inc (inc C x) y) ≤ K * (w x * w y) := by
  have pp := mul_nonneg (show 0 ≤ w x from o.nn x) (show 0 ≤ w y from o.nn y)
  let B : Finset V := {x,y}
  have sub : B ⊆ A := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  by_cases hp : B ∈ P
  · have eq : inc (inc C x) y = C.filter (B ⊆ ·) := by
      ext; simp [inc,B,insert_subset_iff,and_assoc]
    rw [eq]
    have cmp := o.opt _ _ _ _ (o.legal.replace sub (card_pair ne) hp) o.sub o.nn o.le
    have ev : pen w A C ≤ pen w A (replaceP C B) := by
      apply le_of_mul_le_mul_left _ o.apos
      unfold phi at cmp
      linarith only [cmp]
    unfold pen replaceP at ev
    have nm : B ∉ C.filter (fun e => ¬ B ⊆ e) := by simp
    rw [sum_insert nm,← sum_filter_add_sum_filter_not C (B ⊆ ·) (wt w A)] at ev
    have eh : wt w A B = w x * w y := by rw [wt,inter_eq_left.mpr sub,prod_pair ne]
    rw [eh] at ev
    have k1 : (1:ℝ) ≤ K := by exact_mod_cast (by have := o.allowed.r3; have := o.allowed.kr; omega : 1 ≤ K)
    exact (le_of_add_le_add_right ev).trans (le_mul_of_one_le_left pp k1)
  · apply le_trans (sum_le_card_nsmul _ _ (w x*w y) ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lightCount o.legal o.allowed ne hp)) pp
    · intro e he
      obtain ⟨hf,ey⟩ := mem_filter.mp he
      have se : B ⊆ e ∩ A :=
        subset_inter (insert_subset_iff.mpr ⟨(mem_filter.mp hf).2,singleton_subset_iff.mpr ey⟩) sub
      rw [wt,← prod_sdiff se,prod_pair ne]
      exact mul_le_of_le_one_left pp (prod_le_one₀ (fun v _ => o.nn v) (fun v _ => o.le v))

end Fixed

end LooseRamsey
end
