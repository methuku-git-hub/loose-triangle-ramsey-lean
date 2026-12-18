module

public import LooseRamsey.Available

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Reduction to a common probability and ordinary alteration -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}


def inside (H : Family V) (U : Finset V) := H.filter (· ⊆ U)
def score (H : Family V) (A : Finset V) (a : ℝ) (w : V → ℝ) :=
  (∑ v ∈ A, w v) - a * pen w A H

/-- Conditional expectation in one coordinate. -/
lemma round_vertex (H : Family V) (a : ℝ) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) {x : V} (hx : x ∈ A) :
    ∃ u : V → ℝ, 0 ≤ u ∧ (∀ y, u y ≤ p) ∧ (∀ y, y ≠ x → u y = w y) ∧
      (u x = 0 ∨ u x = p) ∧ score H A a w ≤ score H A a u := by
  let d := 1 - a * rate w A H x
  obtain ⟨z,ez,nz⟩ : ∃ z : ℝ, (z = 0 ∨ z = p) ∧ 0 ≤ (z-w x)*d := by
    rcases le_total 0 d with hd|hd
    · exact ⟨p,.inr rfl,mul_nonneg (sub_nonneg.mpr (hi x)) hd⟩
    · exact ⟨0,.inl rfl,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lo x)) hd⟩
  have zb : 0 ≤ z ∧ z ≤ p := by rcases ez with eq|eq <;> rw [eq] <;> simp [hp]
  let u (y : V) := if y = x then z else w y
  have same (y : V) (hy : y ≠ x) : u y = w y := ite_eq_right hy
  have loc (y : V) (hy : y ∉ ({x} : Finset V)) : u y = w y := same y (mt mem_singleton.mpr hy)
  have ux : u x = z := ite_eq_left rfl
  refine ⟨u,fun y => ?_,fun y => ?_,same,by rw [ux]; exact ez,?_⟩
  · change 0 ≤ u y
    unfold u; split; exact zb.1; exact lo y
  · unfold u; split; exact zb.2; exact hi y
  · have s := change_sum (singleton_subset_iff.mpr hx) loc (fun _ => id)
    have e := pen_diff (C:=H) (singleton_subset_iff.mpr hx) loc
      (fun _ _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
    simp only [sum_singleton,id_eq,ux] at s e
    unfold d at nz
    unfold score
    linarith only [nz,s,congrArg (a * ·) e]

lemma round_all (H : Family V) (a : ℝ) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) (D : Finset V) (da : D ⊆ A) :
    ∃ u : V → ℝ, 0 ≤ u ∧ (∀ y, u y ≤ p) ∧ (∀ y ∈ D, u y = 0 ∨ u y = p) ∧
      score H A a w ≤ score H A a u := by
  induction D using Finset.induction_on with
  | empty => exact ⟨w,lo,hi,by simp,le_rfl⟩
  | @insert x D hx ih =>
    obtain ⟨xa,sub⟩ := insert_subset_iff.mp da
    obtain ⟨u,n,k,h,m⟩ := ih sub
    obtain ⟨v,vn,vk,s,ex,mx⟩ := round_vertex H a hp n k xa
    refine ⟨v,vn,vk,?_,m.trans mx⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|yd
    · exact ex
    · rw [s _ (fun eq => hx (eq ▸ yd))]
      exact h _ yd

lemma rounding (a : ℝ) (sub : ∀ e ∈ H, e ⊆ A) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) :
    ∃ U ⊆ A, score H A a w ≤ (U.card:ℝ)*p - a * ∑ e ∈ inside H U, p^e.card := by
  obtain ⟨u,_,_,endp,h⟩ := round_all H a hp lo hi A (Subset.refl A)
  let U := A.filter fun y => u y = p
  have zero (v : V) (va : v ∈ A) (out : v ∉ U) : u v = 0 :=
    (endp v va).resolve_right fun ev => out (mem_filter.mpr ⟨va,ev⟩)
  refine ⟨U,filter_subset _ _,h.trans_eq ?_⟩
  have sm : (∑ y ∈ A, u y) = (U.card:ℝ)*p := by
    rw [← sum_subset (show U ⊆ A from filter_subset _ _) zero,
      sum_congr rfl (show ∀ y ∈ U, u y = p from fun _ hy => (mem_filter.mp hy).2),
      sum_const,nsmul_eq_mul]
  rw [score,sm,pen,inside,sum_filter]
  congr 2
  apply sum_congr rfl
  intro e he
  rw [wt,inter_eq_left.mpr (sub e he)]
  split
  next eu =>
    rw [prod_congr rfl (show ∀ y ∈ e, u y = p from fun _ hy => (mem_filter.mp (eu hy)).2),
      prod_const]
  next eu =>
    obtain ⟨y,ye,yn⟩ := not_subset.mp eu
    exact prod_eq_zero ye (zero _ (sub _ he ye) yn)

lemma alter (ra : Rank H r) (bd : Bounded H t) (U : Finset V) :
    U.card ≤ t + (inside H U).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ind : Indept H U
    · exact (bd _ ind).trans (Nat.le_add_right _ _)
    unfold Indept at ind
    push Not at ind
    obtain ⟨e,he,eu⟩ := ind
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (ra e he).1)
    have incs : inside H (U.erase x) ⊆ (inside H U).erase e := by
      intro f hf
      obtain ⟨fh,sub⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp (sub (eq.symm ▸ hx))).1 rfl,
        mem_filter.mpr ⟨fh,sub.trans (erase_subset _ _)⟩⟩
    have k := ih (U.erase x) (erase_ssubset (eu hx))
    have l := card_le_card incs
    have j := card_erase_add_one (eu hx)
    have m := card_erase_add_one (show e ∈ inside H U from mem_filter.mpr ⟨he,eu⟩)
    omega

lemma thin (ra : Rank H r) (bd : Bounded H t) (U : Finset V) (hp : 0 ≤ p) (p1 : p ≤ 1) :
    (U.card:ℝ)*p - (∑ e ∈ inside H U, p^e.card) ≤ t := by
  obtain ⟨D,du,sc⟩ := rounding (H:=inside H U) (A:=U) (w:=fun _ => p) (p:=1) 1
    (fun _ he => (mem_filter.mp he).2) (by norm_num) (fun _ => hp) (fun _ => p1)
  have eq : inside (inside H U) D = inside H D := by
    ext e
    simp only [inside,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans du⟩,h.2⟩⟩
  have we : pen (fun _ => p) U (inside H U) = ∑ e ∈ inside H U, p^e.card :=
    sum_congr rfl fun e he => by
      rw [wt,inter_eq_left.mpr (mem_filter.mp he).2,prod_const]
  rw [score,we,eq] at sc
  simp only [sum_const,nsmul_eq_mul,one_mul,one_pow,mul_one] at sc
  have z : (D.card:ℝ) ≤ t + ((inside H D).card:ℝ) := by exact_mod_cast alter ra bd D
  linarith only [sc,z]

end LooseRamsey
end
