module

public import LooseRamsey.Addition
public import LooseRamsey.Removal

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Charging the excess to pairs of edges -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}


/-- A common witness s is recorded by taking neighbors in inc C s.
We allow all possible witnesses. Nonnegative extra terms do no harm. -/
lemma adj_sub {s x : V} : adj A (inc C s) x ⊆ adj A C x := by
  intro y hy
  obtain ⟨ne,f,hf,ef⟩ := adjSpec.mp hy
  exact adjSpec.mpr ⟨ne,f,(mem_filter.mp hf).1,ef⟩

lemma adj_flip {x y : V} (hy : y ∈ adj A C x) : x ∈ adj A C y := by
  obtain ⟨ne,f,hf,ef⟩ := adjSpec.mp hy
  exact adjSpec.mpr ⟨ne.symm,f,hf,ef.trans (pair_comm _ _)⟩

lemma adj_inter {x y : V} {e f : Finset V} (h : Legal H P A I C)
    (hf : f ∈ C) (ef : f ∩ A = {x,y}) (xe : x ∉ e) (ye : y ∈ e)
    (no : ∀ s ∈ I, s ∈ e → y ∉ adj A (inc C s) x) : f ∩ e = {y} := by
  have yf := (mem_inter.mp (show y ∈ f ∩ A by rw [ef]; simp)).1
  have xy : x ≠ y := fun eq => xe (eq.symm ▸ ye)
  ext s
  rw [mem_inter,mem_singleton]
  refine ⟨fun ⟨sf,se⟩ => ?_,fun eq => eq.symm ▸ And.intro yf ye⟩
  rcases mem_union.mp (h.live _ hf sf) with sa|si
  · have m := mem_inter.mpr ⟨sf,sa⟩
    rw [ef,mem_insert,mem_singleton] at m
    exact m.resolve_left (fun eq => xe (eq ▸ se))
  · exact (no s si se (adjSpec.mpr ⟨xy,f,mem_filter.mpr ⟨hf,sf⟩,ef⟩)).elim

lemma unmarked {x y z : V} {e : Finset V} (h : Legal H P A I C) (g : Permitted H P r K)
    (ec : e ∈ C) (xe : x ∉ e) (hy : y ∈ adj A C x ∩ e) (hz : z ∈ adj A C x ∩ e)
    (ne : y ≠ z) (ny : ∀ s ∈ I, s ∈ e → y ∉ adj A (inc C s) x)
    (nz : ∀ s ∈ I, s ∈ e → z ∉ adj A (inc C s) x) :
    ∃ s ∈ I, y ∈ adj A (inc C s) x ∧ z ∈ adj A (inc C s) x := by
  obtain ⟨xy,f,hf,ef⟩ := adjSpec.mp (mem_inter.mp hy).1
  obtain ⟨xz,j,hj,ej⟩ := adjSpec.mp (mem_inter.mp hz).1
  by_contra! bad
  have meet : f ∩ j = {x} := by
    ext v
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨vf,vj⟩
      rcases mem_union.mp (h.live _ hf vf) with va|vi
      · have a1 := mem_inter.mpr ⟨vf,va⟩
        have a2 := mem_inter.mpr ⟨vj,va⟩
        rw [ef,mem_insert,mem_singleton] at a1
        rw [ej,mem_insert,mem_singleton] at a2
        exact a1.elim id fun vy => a2.elim id fun vz => (ne (vy.symm.trans vz)).elim
      · exact (bad v vi (adjSpec.mpr ⟨xy,f,mem_filter.mpr ⟨hf,vf⟩,ef⟩)
          (adjSpec.mpr ⟨xz,j,mem_filter.mpr ⟨hj,vj⟩,ej⟩)).elim
    · rintro rfl
      exact ⟨(mem_inter.mp (show v ∈ f ∩ A by rw [ef]; simp)).1,
        (mem_inter.mp (show v ∈ j ∩ A by rw [ej]; simp)).1⟩
  apply g.free _ (h.kind _ hf) _ (h.kind _ hj) _ (h.kind _ ec)
  rw [Loose,meet,adj_inter h hf ef xe (mem_inter.mp hy).2 ny,
    adj_inter h hj ej xe (mem_inter.mp hz).2 nz]
  simp [xe]

def marks (s : V) (Z e : Finset V) : ℝ :=
  ∑ y ∈ Z, if s ∈ e ∧ y ∈ e then (1:ℝ) else 0

def orders (Z e : Finset V) : ℝ :=
  ∑ y ∈ Z, ∑ z ∈ Z, if y ≠ z ∧ y ∈ e ∧ z ∈ e then (1:ℝ) else 0

lemma marks_nn (s : V) (Z e : Finset V) : 0 ≤ marks s Z e :=
  sum_nonneg fun _ _ => by split <;> norm_num
lemma orders_nn (Z e : Finset V) : 0 ≤ orders Z e :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma restrict_sum {D Z : Finset V} (sub : Z ⊆ D) (f : V → ℝ) :
    (∑ x ∈ D, if x ∈ Z then f x else 0) = ∑ x ∈ Z, f x := by
  rw [sum_ite_mem,inter_eq_right.mpr sub]

lemma sum_ones (D : Finset V) : (∑ _y ∈ D, (1:ℝ)) = D.card := by simp

lemma mark_count (I D e : Finset V) (Z : V → Finset V) (sub : ∀ s, Z s ⊆ D)
    (M : Finset V) (ms : M ⊆ D ∩ e) (hit : ∀ y ∈ M, ∃ s ∈ I, s ∈ e ∧ y ∈ Z s) :
    (M.card:ℝ) ≤ ∑ s ∈ I, marks s (Z s) e := by
  let f (y s : V) := if y ∈ Z s then (if s ∈ e ∧ y ∈ e then (1:ℝ) else 0) else 0
  have nn (y s : V) : 0 ≤ f y s := by unfold f; split_ifs <;> norm_num
  have eq : (∑ y ∈ D, ∑ s ∈ I, f y s) = ∑ s ∈ I, marks s (Z s) e := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => restrict_sum (sub s) _
  rw [← eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (ms.trans inter_subset_left)
    (fun y _ _ => sum_nonneg (fun s _ => nn y s)))
  rw [← sum_ones M]
  apply sum_le_sum
  intro y hy
  obtain ⟨s,si,se,yz⟩ := hit y hy
  have ye := (mem_inter.mp (ms hy)).2
  exact le_trans (by simp [f,yz,se,ye] : 1 ≤ f y s)
    (single_le_sum (f:=f y) (fun j _ => nn y j) si)

lemma orders_count (I D e : Finset V) (Z : V → Finset V) (sub : ∀ s, Z s ⊆ D)
    (R : Finset V) (rs : R ⊆ D ∩ e)
    (hit : ∀ y ∈ R, ∀ z ∈ R, y ≠ z → ∃ s ∈ I, y ∈ Z s ∧ z ∈ Z s) :
    2*((R.card:ℝ)-1) ≤ ∑ s ∈ I, orders (Z s) e := by
  let f (y z s : V) := if y ∈ Z s then (if z ∈ Z s then
    (if y ≠ z ∧ y ∈ e ∧ z ∈ e then (1:ℝ) else 0) else 0) else 0
  have nn (y z s : V) : 0 ≤ f y z s := by unfold f; split_ifs <;> norm_num
  have eq : (∑ y ∈ D, ∑ z ∈ D, ∑ s ∈ I, f y z s) = ∑ s ∈ I, orders (Z s) e := by
    simp_rw [show ∀ y, (∑ z ∈ D, ∑ s ∈ I, f y z s) = ∑ s ∈ I, ∑ z ∈ D, f y z s
      from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    unfold orders
    symm
    apply sum_subset_zero_on_sdiff (sub s)
    · intro y hy
      simp [f,(mem_sdiff.mp hy).2]
    · intro y hy
      simp only [f,hy,ite_true]
      exact (restrict_sum (sub s) _).symm
  rw [← eq]
  have rd := rs.trans inter_subset_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg rd
    (fun y _ _ => sum_nonneg fun z _ => sum_nonneg fun s _ => nn y z s))
  calc
    _ ≤ (R.card:ℝ)*((R.card:ℝ)-1) := by
      have : (R.card:ℝ) = 0 ∨ (R.card:ℝ) = 1 ∨ 2 ≤ (R.card:ℝ) := by
        exact_mod_cast (by omega : R.card = 0 ∨ R.card = 1 ∨ 2 ≤ R.card)
      rcases this with h|h|h <;> nlinarith
    _ = ∑ _y ∈ R, ((R.card:ℝ)-1) := by simp [mul_sub]
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((erase_subset y R).trans rd)
        (fun z _ _ => sum_nonneg fun s _ => nn y z s))
      have card : ((R.erase y).card:ℝ)+1 = R.card := by exact_mod_cast card_erase_add_one hy
      rw [← card,add_sub_cancel_right,← sum_ones (R.erase y)]
      apply sum_le_sum
      intro z hz
      obtain ⟨zy,zr⟩ := mem_erase.mp hz
      obtain ⟨s,si,ys,zs⟩ := hit y hy z zr zy.symm
      have ye := (mem_inter.mp (rs hy)).2
      have ze := (mem_inter.mp (rs zr)).2
      exact le_trans (by simp [f,ys,zs,ye,ze,zy.symm] : 1 ≤ f y z s)
        (single_le_sum (f:=f y z) (fun j _ => nn y z j) si)


lemma charge_cover (h : Legal H P A I C) (g : Permitted H P r K) (x : V)
    {e : Finset V} (he : e ∈ C) :
    2*excess (adj A C x) x e ≤ ∑ s ∈ I,
      (2*marks s (adj A (inc C s) x) e + orders (adj A (inc C s) x) e) := by
  let D := adj A C x
  let Z (s : V) := adj A (inc C s) x
  have sub (s : V) : Z s ⊆ D := adj_sub
  by_cases empty : x ∈ e ∨ Disjoint e (adj A C x)
  · rw [excess,ite_eq_left empty,mul_zero]
    exact sum_nonneg fun s _ => add_nonneg
      (mul_nonneg (by norm_num) (marks_nn _ _ _)) (orders_nn _ _)
  let M := (D ∩ e).filter fun y => ∃ s ∈ I, s ∈ e ∧ y ∈ Z s
  let R := (D ∩ e) \ M
  have ms : M ⊆ D ∩ e := filter_subset _ _
  have rs : R ⊆ D ∩ e := sdiff_subset
  have no (y : V) (hy : y ∈ R) : ∀ s ∈ I, s ∈ e → y ∉ Z s :=
    fun s si se m => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨rs hy,s,si,se,m⟩)
  have mc := mark_count I D e Z sub M ms fun _ hy => (mem_filter.mp hy).2
  have oc := orders_count I D e Z sub R rs fun y hy z hz ne =>
    unmarked h g he (not_or.mp empty).1 (rs hy) (rs hz) ne (no y hy) (no z hz)
  have eq : (R.card:ℝ) + M.card = (D ∩ e).card := by exact_mod_cast card_sdiff_add_card_eq_card ms
  rw [excess,ite_eq_right empty,sum_add_distrib,← mul_sum]
  simp only [Z,D] at eq mc oc
  linarith only [eq,mc,oc]

end LooseRamsey
end

/-! # Summing the charges at the two ends of a pair -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}


lemma mark_sum (s : V) (Z : Finset V) :
    ∑ e ∈ C, marks s Z e * wt w A e = ∑ y ∈ Z, pen w A (inc (inc C s) y) := by
  simp only [marks,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [pen,inc,inc,filter_filter,sum_filter]

lemma order_sum (Z : Finset V) :
    ∑ e ∈ C, orders Z e * wt w A e =
      ∑ y ∈ Z, ∑ z ∈ Z, if y ≠ z then pen w A (inc (inc C y) z) else 0 := by
  simp only [orders,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases ne : y ≠ z
  · simp [ne,pen,inc,filter_filter,sum_filter]
  · simp [ne]

lemma reverse_adj (C : Family V) (A : Finset V) (f : V → V → ℝ) :
    (∑ x ∈ A, ∑ y ∈ adj A C x, f x y) = ∑ y ∈ A, ∑ x ∈ adj A C y, f x y := by
  have sub (x : V) : adj A C x ⊆ A := fun _ hy => (adjMem hy).2
  simp_rw [← restrict_sum (sub _)]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    if_congr ⟨adj_flip,adj_flip⟩ rfl rfl

def markCost (w : V → ℝ) (A : Finset V) (C : Family V) (s x : V) :=
  w x * ∑ e ∈ C, marks s (adj A (inc C s) x) e * wt w A e

def orderCost (w : V → ℝ) (A : Finset V) (C : Family V) (s x : V) :=
  w x * ∑ e ∈ C, orders (adj A (inc C s) x) e * wt w A e

lemma cover_sum (h : Legal H P A I C) (g : Permitted H P r K) (nn : 0 ≤ w) :
    2 * (∑ x ∈ A, mistake w A C x) ≤
      ∑ s ∈ I, (2 * (∑ x ∈ A, markCost w A C s x) + ∑ x ∈ A, orderCost w A C s x) := by
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have t := mul_le_mul_of_nonneg_left (sum_le_sum (fun e he =>
    mul_le_mul_of_nonneg_right (charge_cover h g x he) (wt_nn nn A e)))
    (show 0 ≤ w x from nn x)
  simp only [sum_mul,add_mul] at t
  rw [sum_comm (s:=C) (t:=I)] at t
  simp only [mistake,markCost,orderCost,mul_sum,sum_add_distrib,mul_add] at t ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using t

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w)
include o

lemma sum_marks (s : V) :
    (∑ x ∈ A, markCost w A C s x) ≤ ∑ y ∈ A, w y * rate w A (inc C s) y ^ 2 := by
  simp only [markCost,mark_sum,mul_sum]
  rw [reverse_adj (inc C s) A (fun x y => w x * pen w A (inc (inc C s) y))]
  apply sum_le_sum
  intro y hy
  rw [← sum_mul,← dec_rate hy]
  have h := neighbors_le (A:=A) (C:=inc C s) (x:=y) (D:=adj A (inc C s) y) o.nn
    (fun _ hm => adjSpec.mp hm)
  apply le_trans (mul_le_mul_of_nonneg_right h
    (mul_nonneg (show 0 ≤ w y from o.nn y) (rate_nn o.nn A (inc C s) y)))
  exact le_of_eq (by ring)

lemma sum_orders (s : V) :
    (∑ x ∈ A, orderCost w A C s x) ≤ K * ∑ x ∈ A, w x * rate w A (inc C s) x ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  let Z := adj A (inc C s) x
  have h := neighbors_le (A:=A) (C:=inc C s) (x:=x) (D:=Z) o.nn (fun _ hm => adjSpec.mp hm)
  rw [orderCost,order_sum,mul_left_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w x from o.nn x)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun y (_ : y ∈ Z) => (show 0 ≤ w y from o.nn y))) h 2)
    (Nat.cast_nonneg K))
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  split
  · exact o.pairCap (adjMem hy).2 (adjMem hz).2 (by assumption)
  · exact mul_nonneg (by positivity) (mul_nonneg (o.nn y) (o.nn z))

lemma cost (s : V) :
    a * (2 * (∑ x ∈ A, markCost w A C s x) + ∑ x ∈ A, orderCost w A C s x)
      ≤ ∑ v ∈ A, squareGain a w A C s v := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (o.sum_marks s) (by norm_num : (0:ℝ) ≤ 2))
      (o.sum_orders s)) o.apos.le)
  rw [← add_mul,add_comm 2 (K:ℝ),← o.value,mul_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by rw [squareGain]; ring)

/-- Claim 3.3. The left side is twice the total error, and
squareGain is twice the summand of the removal bound. -/
theorem marking_bound : a * (2 * ∑ x ∈ A, mistake w A C x)
    ≤ ∑ s ∈ I, ∑ v ∈ A, squareGain a w A C s v := by
  have first := mul_le_mul_of_nonneg_left (cover_sum o.legal o.allowed o.nn) o.apos.le
  conv_rhs at first => rw [mul_sum]
  exact first.trans (sum_le_sum (fun s _ => o.cost s))

theorem errors : a * (∑ x ∈ A, mistake w A C x) ≤ 2*L*I.card := by
  have k := o.marking_bound.trans (sum_le_sum (fun _ hs => o.removal hs))
  rw [sum_const,nsmul_eq_mul] at k
  linarith only [k]

theorem maxBound (bd : Bounded H t) (lp : 0 ≤ L) :
    phi zeta L a A I C w ≤ 4*L*t + 2*exp (-L)*(∑ v ∈ U, zeta v) := by
  have goal := sum_le_sum (fun x hx => o.addition hx)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at goal
  have ent := sum_le_sum (fun x (_ : x ∈ A) => tilt (D:=L) (o.pos x) (show 0 ≤ w x from o.nn x))
  rw [sum_sub_distrib,← mul_sum,← sum_mul] at ent
  have count := mul_le_mul_of_nonneg_left (show (I.card:ℝ) ≤ t by
    exact_mod_cast bd _ o.legal.ind) lp
  have size := mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg o.sub (fun v _ _ => (o.pos v).le)) (exp_pos (-L)).le
  unfold phi
  linarith only [goal,ent,count,size,o.errors,mul_nonneg o.apos.le (pen_nn o.nn A C)]

end Fixed

end LooseRamsey
end
