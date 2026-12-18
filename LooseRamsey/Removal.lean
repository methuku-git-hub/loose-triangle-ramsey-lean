module

public import LooseRamsey.Potential

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Removing one selected vertex -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}


/-- A term of twice the saving credited to s. The rate does not include a. -/
def squareGain (a : ℝ) (w : V → ℝ) (A : Finset V) (C : Family V) (s v : V) :=
  w v * (a * rate w A (inc C s) v)^2

lemma exp_quad {d : ℝ} (hd : 0 ≤ d) : 1 + d + d^2/2 ≤ exp d := by
  have k := sum_le_exp_of_nonneg hd 3
  norm_num [sum_range_succ,Nat.factorial] at k
  linarith only [k]

lemma released {d D u : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hu : u = b * exp (-(d+D))) :
    u*d^2 ≤ 2*(h b (b*exp (-D)) - h b u - D*(b*exp (-D)-u)) := by
  have eq : h b u - (d+D)*u = u := by rw [hu,tilt_eq hb]
  have e : u*exp d = b*exp (-D) := by rw [hu,mul_assoc,← exp_add]; ring_nf
  have k := mul_le_mul_of_nonneg_left (exp_quad hd) (show 0 ≤ u by rw [hu]; positivity)
  rw [e] at k
  linarith only [eq,k,tilt_eq (D:=D) hb]

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w) {s : V}
include o

lemma lightRate (hs : s ∈ I) {v : V} (hv : v ∈ A) (light : {s,v} ∉ P) :
    rate w A (inc C s) v ≤ K * b := by
  have ne : s ≠ v := fun e => disjoint_left.mp o.legal.dis hv (e ▸ hs)
  apply le_trans (sum_le_card_nsmul _ _ b ?_)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (lightCount o.legal o.allowed ne light)) o.bpos.le
  · intro e he
    obtain ⟨hf,ve⟩ := mem_filter.mp he
    have lo := o.legal.low e (mem_filter.mp hf).1
    have pos : 0 < ((e ∩ A).erase v).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨ve,hv⟩)]
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    rw [remWt,← prod_erase_mul _ _ hy]
    exact (mul_le_of_le_one_left (show 0 ≤ w y from o.nn y)
      (prod_le_one₀ (fun z _ => o.nn z) (fun z _ => o.le z))).trans
      (o.cap (mem_inter.mp (mem_erase.mp hy).2).2)

lemma lightTotal (hs : s ∈ I) (T : Finset V) (ta : T ⊆ A)
    (light : ∀ v ∈ T, {s,v} ∉ P) :
    ∑ v ∈ T, squareGain a w A C s v ≤ 2*a*pen w A (inc C s) := by
  let B := a * K * b
  have an := o.apos.le
  have bn : 0 ≤ B := mul_nonneg (mul_nonneg an (by positivity)) o.bpos.le
  calc
    _ ≤ ∑ v ∈ T, B*a*pen w A (inc (inc C s) v) := by
      apply sum_le_sum
      intro v hv
      have lb : a * rate w A (inc C s) v ≤ B := by
        unfold B; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (o.lightRate hs (ta hv) (light v hv)) an
      have nn := mul_nonneg an (rate_nn o.nn A (inc C s) v)
      rw [squareGain,sq,← dec_rate (ta hv)]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lb nn)
        (show 0 ≤ w v from o.nn v))
      exact le_of_eq (by ring)
    _ = B*a*∑ e ∈ inc C s, ((T ∩ e).card:ℝ)*wt w A e := by rw [← mul_sum,countInc]
    _ ≤ _ := by
      rw [pen,mul_sum,mul_sum]
      apply sum_le_sum
      intro e he
      obtain ⟨ec,se⟩ := mem_filter.mp he
      have sub : T ∩ e ⊆ e.erase s := by
        intro y hy
        obtain ⟨yt,ye⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun eq => disjoint_left.mp o.legal.dis (ta yt) (eq.symm ▸ hs),ye⟩
      have cnt : ((T ∩ e).card:ℝ) ≤ (r:ℝ)-1 := by
        rw [le_sub_iff_add_le]
        have hh := card_le_card sub
        rw [card_erase_of_mem se] at hh
        have := legalSize o.legal o.allowed ec
        have := o.allowed.r3
        exact_mod_cast (by omega : (T ∩ e).card + 1 ≤ r)
      have q : B*((T ∩ e).card:ℝ) ≤ 2 :=
        (mul_le_mul_of_nonneg_left cnt bn).trans o.small
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q an) (wt_nn o.nn A e))
      exact le_of_eq (by ring)

/-- All released coordinates associated to permitted pairs can be
optimized in one comparison. Each surviving edge sees at most one. -/
lemma heavyTotal (hs : s ∈ I) (D : Finset V) (da : D ⊆ A)
    (heavy : ∀ v ∈ D, {s,v} ∈ P) :
    (∑ v ∈ D, squareGain a w A C s v) + 2*a*pen w A (inc C s) ≤ 4*L := by
  let F := keep C {s}
  let u (v : V) := if v ∈ D then zeta v * exp (-(a * rate w A F v)) else w v
  have same (v : V) (vn : v ∉ D) : u v = w v := ite_eq_right vn
  have lo : 0 ≤ u := by
    intro v
    change 0 ≤ u v
    unfold u
    split
    · exact (mul_pos (o.pos v) (exp_pos _)).le
    · exact o.nn v
  have hi : u ≤ 1 := by
    intro v
    change u v ≤ 1
    unfold u
    split
    · exact (mul_le_of_le_one_right (o.pos v).le (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg o.apos.le (rate_nn o.nn _ _ _))))).trans ((o.bound v).trans o.b1)
    · exact o.le v
  have once (e : Finset V) (he : e ∈ F) : (D ∩ e).card ≤ 1 := by
    change e ∈ keep C {s} at he
    rw [keep_single] at he
    obtain ⟨ec,se⟩ := mem_filter.mp he
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,xe⟩ := mem_inter.mp hx
    obtain ⟨yd,ye⟩ := mem_inter.mp hy
    by_contra ne
    exact o.allowed.free _ (mem_union_right _ (heavy _ xd)) _ (mem_union_right _ (heavy _ yd))
      _ (o.legal.kind _ ec) (twoArms se xe ye ne)
  have cmp := o.opt _ _ _ _ (o.legal.remove hs) o.sub lo hi
  have ci : ((I.erase s).card:ℝ) + 1 = I.card := by exact_mod_cast card_erase_add_one hs
  have dif : (∑ v ∈ D, squareGain a w A C s v) ≤ 2 * (((∑ v ∈ A, h (zeta v) (u v)) -
      ∑ v ∈ A, h (zeta v) (w v)) - a*(pen u A F - pen w A F)) := by
    rw [change_sum da same,pen_diff da same once,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro v hv
    have eq : w v = zeta v * exp (-(a * rate w A (inc C s) v + a * rate w A F v)) := by
      rw [← mul_add,show rate w A (inc C s) v + rate w A F v = rate w A C v
        from split_rate w A C v s]
      exact o.stat (da hv)
    rw [show u v = zeta v * exp (-(a * rate w A F v)) from ite_eq_left hv,
      mul_comm (zeta v * exp _ - _),← mul_assoc a]
    exact released (o.pos v) (mul_nonneg o.apos.le (rate_nn o.nn _ _ _)) eq
  change phi zeta L a A (I.erase s) F u ≤ _ at cmp
  have total : pen w A (inc C s) + pen w A F = pen w A C := split_pen w A C s
  unfold phi at cmp
  linarith only [dif,cmp,congrArg (a * ·) total,congrArg (L * ·) ci]

theorem removal (hs : s ∈ I) : ∑ v ∈ A, squareGain a w A C s v ≤ 4*L := by
  rw [← sum_filter_add_sum_filter_not A (fun v => {s,v} ∈ P)]
  exact (add_le_add_right (o.lightTotal hs _ (filter_subset _ _)
    (fun _ hv => (mem_filter.mp hv).2)) _).trans
    (o.heavyTotal hs _ (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2))

end Fixed

end LooseRamsey
end
