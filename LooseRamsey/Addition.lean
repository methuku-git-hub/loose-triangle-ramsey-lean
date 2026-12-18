module

public import LooseRamsey.Potential

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Adding a vertex and discarding its neighbors -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}


/-- Summing over neighbors charges distinct edges. -/
lemma neighbors_le {D : Finset V} {x : V} (nn : 0 ≤ w)
    (wit : ∀ y ∈ D, x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y}) :
    ∑ y ∈ D, w y ≤ rate w A C x := by
  choose f fc fe using fun y hy => (wit y hy).2
  have er (y : V) (hy : y ∈ D) : (f y hy ∩ A).erase x = {y} := by
    rw [fe]; simp [(wit y hy).1]
  have inj : ∀ y hy z hz, f y hy = f z hz → y = z := by
    intro y hy z hz eq
    apply singleton_injective
    rw [← er y hy,← er z hz,eq]
  have sub : D.attach.image (fun y => f y.1 y.2) ⊆ inc C x := by
    intro e he
    obtain ⟨⟨y,hy⟩,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨fc _ _,(mem_inter.mp (show x ∈ f y hy ∩ A by rw [fe]; simp)).1⟩
  have hi : Function.Injective (fun y : ↥D => f y.1 y.2) :=
    fun _ _ eq => Subtype.ext (inj _ _ _ _ eq)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=remWt w A x) sub
    (fun _ _ _ => rem_nn nn _ _ _))
  rw [sum_image hi.injOn,← sum_attach D w]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [remWt,er,prod_singleton])

/-- The number of excess charges. Disjoint edges and edges through x
make no contribution. -/
def excess (D : Finset V) (x : V) (e : Finset V) : ℝ :=
  if x ∈ e ∨ Disjoint e D then 0 else ((D ∩ e).card : ℝ) - 1

def mistake (w : V → ℝ) (A : Finset V) (C : Family V) (x : V) :=
  w x * ∑ e ∈ C, excess (adj A C x) x e * wt w A e

def gainEdges (C : Family V) (D : Finset V) (x : V) :=
  C.filter (fun e => x ∈ e ∧ ¬Disjoint e D)

lemma adj_paid (nn : 0 ≤ w) {x : V} (hx : x ∈ A) :
    w x * ∑ y ∈ adj A C x, w y ≤ pen w A (gainEdges C (adj A C x) x) := by
  let D := adj A C x
  let B := gainEdges C D x
  have eq : inc B x = B := filter_true_of_mem (fun e he => (mem_filter.mp he).2.1)
  have wit (y : V) (hy : y ∈ D) : x ≠ y ∧ ∃ e ∈ B, e ∩ A = {x,y} := by
    obtain ⟨ne,e,ec,ee⟩ := adjSpec.mp hy
    have sub := inter_subset_left (s₁:=e) (s₂:=A)
    rw [ee] at sub
    exact ⟨ne,e,mem_filter.mpr ⟨ec,sub (by simp),fun d =>
      disjoint_left.mp d (sub (by simp : y ∈ ({x,y} : Finset V))) hy⟩,ee⟩
  have k := mul_le_mul_of_nonneg_left (neighbors_le nn wit) (show 0 ≤ w x from nn x)
  rwa [dec_rate hx,eq] at k

lemma reject_pen (x : V) :
    pen w (A.erase x) (keep C {x}) = pen w A (keep C {x}) := by
  apply sum_congr rfl
  intro e he
  rw [wt,wt,← sdiff_singleton_eq_erase,sameSup (mem_filter.mp he).2]

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w) {x : V}
include o

lemma row (hx : x ∈ A) {e : Finset V} (he : e ∈ C) :
    let D := adj A C x
    let q := w x
    q * (a * ((D ∩ e).card:ℝ) * wt w A e) +
      a * (q * (if Disjoint e D then wt w ((A \ D).erase x) e else 0) +
        (1-q) * (if x ∉ e then wt w A e else 0)) +
      (if x ∈ e ∧ ¬Disjoint e D then wt w A e else 0)
    ≤ a * wt w A e + a * q * (excess D x e * wt w A e) := by
  let D := adj A C x
  dsimp only
  by_cases hd : Disjoint e D
  · have eq : D ∩ e = ∅ := disjoint_iff_inter_eq_empty.mp hd.symm
    have st : wt w ((A \ D).erase x) e = remWt w A x e := by
      rw [wt,inter_erase,sameSup hd]; rfl
    by_cases xe : x ∈ e
    · simp only [D] at hd eq st
      simp [excess,hd,eq,xe,st,dec_wt hx xe]
    · have rem : remWt w A x e = wt w A e := by
        rw [remWt,erase_eq_of_notMem (fun h => xe (mem_inter.mp h).1)]; rfl
      simp only [D] at hd eq st
      simp [excess,hd,eq,xe,st,rem]; ring_nf; exact le_rfl
  · have cnt (xe : x ∈ e) : (D ∩ e).card + 1 ≤ r := by
      have sub : D ∩ e ⊆ e.erase x := fun y hy => mem_erase.mpr
        ⟨(adjSpec.mp (mem_inter.mp hy).1).1.symm,(mem_inter.mp hy).2⟩
      have f := card_le_card sub
      rw [card_erase_of_mem xe] at f
      have := legalSize o.legal o.allowed he
      have := o.allowed.r3
      omega
    simp only [D] at hd cnt
    by_cases xe : x ∈ e
    · have kr : (3:ℝ) ≤ K := by exact_mod_cast o.allowed.r3.trans o.allowed.kr
      have ar : (3:ℝ) ≤ a := by linarith [o.value]
      have cut : a * w x * ((adj A C x ∩ e).card:ℝ) ≤ 2 := by
        have ck : ((adj A C x ∩ e).card:ℝ) ≤ (r:ℝ)-1 :=
          le_sub_iff_add_le.mpr (by exact_mod_cast cnt xe)
        apply le_trans _ o.small
        exact mul_le_mul (mul_le_mul
          (le_mul_of_one_le_right o.apos.le (by linarith : (1:ℝ) ≤ K)) (o.cap hx)
          (o.nn x) (mul_nonneg o.apos.le (by positivity))) ck
          (by positivity) (mul_nonneg (mul_nonneg o.apos.le (by positivity)) o.bpos.le)
      simp [excess,hd,xe]
      linarith only [mul_le_mul_of_nonneg_right (show a * w x * ((adj A C x ∩ e).card:ℝ) + 1 ≤ a by
        linarith) (wt_nn o.nn A e)]
    · simp [excess,hd,xe]; ring_nf; exact le_rfl



lemma trial_pen (hx : x ∈ A) :
    let D := adj A C x
    w x * (∑ y ∈ D, h (zeta y) (w y)) +
      a * (w x * pen w ((A \ D).erase x) (keep C D) +
        (1-w x) * pen w A (keep C {x}))
      ≤ a * pen w A C + a * mistake w A C x := by
  let D := adj A C x
  have ent : (∑ y ∈ D, h (zeta y) (w y)) = (∑ y ∈ D, w y) +
      ∑ e ∈ C, a * ((D ∩ e).card:ℝ) * wt w A e := by
    rw [sum_congr rfl (fun y hy => o.entropy (adjMem (show y ∈ D from hy)).2),
      sum_add_distrib,← mul_sum,countInc,mul_sum]
    simp only [mul_assoc]
  have rows := sum_le_sum (fun e he => o.row hx he)
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at rows
  change w x * (∑ y ∈ D, h (zeta y) (w y)) + a * (w x * pen w ((A \ D).erase x) (keep C D)
    + (1-w x) * pen w A (keep C {x})) ≤ _
  rw [ent,keep_single]
  have pay := adj_paid (C:=C) o.nn hx
  unfold gainEdges pen at pay
  unfold pen keep mistake
  unfold D
  linarith only [rows,pay]

/-- Compare the same maximum with both outcomes, with coefficients
w x and 1 - w x. -/
theorem addition (hx : x ∈ A) : 2*L*w x ≤ h (zeta x) (w x) + a*mistake w A C x := by
  let D := adj A C x
  have nx : x ∉ D := fun j => (adjSpec.mp j).1 rfl
  have da : D ⊆ A := fun _ hy => (adjMem hy).2
  have add := o.opt _ _ _ w (o.legal.select hx)
    ((erase_subset _ _).trans (sdiff_subset.trans o.sub)) o.nn o.le
  have drop := o.opt _ _ _ w (o.legal.discard (singleton_subset_iff.mpr hx))
    (sdiff_subset.trans o.sub) o.nn o.le
  have xn := disjoint_left.mp o.legal.dis hx
  rw [phi,card_insert_of_notMem xn,Nat.cast_add,Nat.cast_one,phi] at add
  rw [sdiff_singleton_eq_erase,phi,reject_pen,phi] at drop
  have d1 := mul_le_mul_of_nonneg_left add (show 0 ≤ w x from o.nn x)
  have d2 := mul_le_mul_of_nonneg_left drop (sub_nonneg.mpr (show w x ≤ 1 from o.le x))
  have ea := sum_erase_add (A \ D) (fun v => h (zeta v) (w v)) (mem_sdiff.mpr ⟨hx,nx⟩)
  have ed := sum_erase_add A (fun v => h (zeta v) (w v)) hx
  have es := sum_sdiff (f:=fun v => h (zeta v) (w v)) da
  have q := o.trial_pen hx
  simp only [D] at ea es
  linarith only [d1,d2,q,congrArg (w x * ·) ea,congrArg (w x * ·) es,
    congrArg ((1-w x) * ·) ed]
end Fixed

end LooseRamsey
end
