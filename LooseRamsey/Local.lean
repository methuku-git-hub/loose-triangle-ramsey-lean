module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Local estimates for the counting and withdrawal arguments
-/

/- Finite-sum verification for the withdrawal argument.
The final lemma combines the gains of the two kinds of step. -/
open Finset
noncomputable section
namespace Withdrawal
variable {V S E : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq E]

/-- The total mass of a covered set is at most the sum of the covering bounds. -/
lemma cover_mass {ι : Type} (f : E → ℝ) (hf : ∀ e, 0 ≤ f e)
    (C : Finset E) (A : Finset ι) (U : ι → Finset E) (b : ι → ℝ)
    (cov : ∀ e ∈ C, ∃ i ∈ A, e ∈ U i)
    (bd : ∀ i ∈ A, ∑ e ∈ U i, f e ≤ b i) : ∑ e ∈ C, f e ≤ ∑ i ∈ A, b i := by
  calc
    _ ≤ ∑ e ∈ C, ∑ i ∈ A, if e ∈ U i then f e else 0 := by
      apply sum_le_sum
      intro e he
      obtain ⟨i, hi, h⟩ := cov e he
      have hs := single_le_sum (s := A) (f := fun k => if e ∈ U k then f e else 0)
        (fun k _ => by split <;> simp [hf]) hi
      simpa only [ite_eq_left h] using hs
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [sum_ite_mem]
      exact le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun e _ _ => hf e)) (bd i hi)

omit [Fintype V] [DecidableEq V] in
/-- The set P y z contains the constraints through y,z (empty on the
diagonal). T s y contains the constraints through y with s in the label.
N s x contains the neighbours y whose chosen witness carries s. -/
theorem local_count (x : V) (K : ℝ) (hk : 0 ≤ K)
    (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) (u : E → ℝ) (hu : ∀ e, 0 ≤ u e)
    (N : S → V → Finset V) (d : S → V → ℝ) (C : Finset E)
    (P : V → V → Finset E) (T : S → V → Finset E)
    (hP : ∀ y z, ∑ e ∈ P y z, u e ≤ w y * K * w z)
    (hT : ∀ s y, ∑ e ∈ T s y, u e ≤ w y * d s y)
    (hd : ∀ s, ∑ z ∈ N s x, w z ≤ d s x)
    (cov : ∀ e ∈ C, ∃ s, ∃ y ∈ N s x,
      (∃ z ∈ N s x, e ∈ P y z) ∨ e ∈ T s y) :
    ∑ e ∈ C, u e ≤ ∑ s, ∑ y ∈ N s x, w y * (K*d s x + d s y) := by
  let G := fun (s : S) (y : V) => ((N s x).biUnion (P y)) ∪ T s y
  apply cover_mass u hu C univ (fun s => (N s x).biUnion (G s))
  · intro e he
    obtain ⟨s,y,hy,hor⟩ := cov e he
    exact ⟨s, mem_univ _, mem_biUnion.mpr ⟨y,hy,mem_union.mpr
      (hor.imp_left mem_biUnion.mpr)⟩⟩
  intro s _
  apply cover_mass u hu _ (N s x) (G s) _ (fun _ he => mem_biUnion.mp he)
  intro y _
  have h1 := cover_mass u hu ((N s x).biUnion (P y)) (N s x) (P y)
    (fun z => w y * K * w z) (fun _ he => mem_biUnion.mp he) (fun z _ => hP y z)
  rw [← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hd s) (mul_nonneg (hw y) hk))
  unfold G
  rw [mul_add, ← mul_assoc]
  refine le_trans ?_ (add_le_add h2 (hT s y))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun e _ => hu e))

/-- Swap the two available endpoints. Both orientations must use the same
witness. This is a statement about the sum over x, not a fixed x. -/
lemma reverse_pairs (w g : V → ℝ) (N : V → Finset V)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) :
    ∑ x, ∑ y ∈ N x, w x * w y * g y = ∑ x, ∑ y ∈ N x, w x * w y * g x := by
  have expand (x : V) (f : V → ℝ) :
      (∑ y ∈ N x, f y) = ∑ y, if y ∈ N x then f y else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : x ∈ N y
  · simp [h,(sym y x).mp h,mul_comm]
  · simp [h,mt (sym y x).mpr h]

/-- R is indexed by x first. The identity with the sum over nonempty levels
is proved below. -/
def layered (w : V → ℝ) (d : S → V → ℝ) (η : ℝ) :=
  ∑ s, ∑ x, (⌊d s x / η⌋₊ : ℝ) * (w x * d s x)

lemma level_budget (η a t u : ℝ) (he : 0 < η) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hut : u ≤ t) :
    a*u*t ≤ η * (a*u + (⌊t/η⌋₊ : ℝ) * (a*t)) := by
  have f := ((div_lt_iff₀ he).mp (Nat.lt_floor_add_one (t/η))).le
  have h := mul_le_mul_of_nonneg_left f (mul_nonneg ha hu)
  have q := mul_le_mul_of_nonneg_left hut (mul_nonneg (mul_nonneg he.le ha)
    (Nat.cast_nonneg (α := ℝ) ⌊t/η⌋₊))
  linarith only [h,q]

/-- Finite version of the last half of Lemma 3.13. F may be supplied by
local_count. N s x is the set of witness neighbours for label element s. -/
theorem aggregate (w F : V → ℝ) (N : S → V → Finset V) (d : S → V → ℝ)
    (K η r M : ℝ) (hk : 0 ≤ K) (he : 0 < η) (hw : ∀ x, 0 ≤ w x)
    (sym : ∀ s x y, y ∈ N s x ↔ x ∈ N s y)
    (hd : ∀ s x, ∑ y ∈ N s x, w y ≤ d s x)
    (base : (∑ s, ∑ x, w x*(∑ y ∈ N s x, w y)) ≤ r*M)
    (bound : ∀ x, F x ≤ ∑ s, ∑ y ∈ N s x, w y * (K*d s x + d s y)) :
    ∑ x, w x * F x ≤ (K+1)*η*(r*M + layered w d η) := by
  let D := fun s => ∑ x, ∑ y ∈ N s x, w x * w y * d s x
  have unroll (s : S) :
      (∑ x, ∑ y ∈ N s x, w x * (w y * (K*d s x + d s y))) = (K+1)*D s := by
    have expand (x y : V) : w x * (w y * (K*d s x + d s y)) =
        K*(w x * w y * d s x) + w x * w y * d s y := by ring
    simp_rw [expand, sum_add_distrib, ← mul_sum]
    rw [reverse_pairs w (d s) (N s) (sym s)]
    unfold D
    ring
  have aux : ∑ s, D s ≤ η*(r*M + layered w d η) := by
    calc
      _ ≤ η*((∑ s, ∑ x, w x*(∑ y ∈ N s x, w y)) + layered w d η) := by
        unfold layered D
        rw [← sum_add_distrib, mul_sum]
        apply sum_le_sum
        intro s _
        rw [← sum_add_distrib, mul_sum]
        apply sum_le_sum
        intro x _
        rw [← sum_mul, ← mul_sum]
        exact level_budget _ _ _ _ he (hw x) (sum_nonneg (fun y _ => hw y)) (hd s x)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left base _) he.le
  calc
    _ ≤ ∑ x, w x * (∑ s, ∑ y ∈ N s x, w y * (K*d s x + d s y)) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (hw x))
    _ = (K+1) * ∑ s, D s := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun s _ => unroll s)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left aux (by positivity)

/-- The multiplicity of a neighbour across s is its one witness's label size. -/
lemma witness_mass (w : V → ℝ) (N : S → V → Finset V) (A : V → Finset V)
    (r : ℝ) (hw : ∀ x, 0 ≤ w x) (sub : ∀ s x, N s x ⊆ A x)
    (card : ∀ x y, ((univ.filter fun s => y ∈ N s x).card : ℝ) ≤ r) :
    (∑ s, ∑ x, w x * (∑ y ∈ N s x, w y)) ≤ r * ∑ x, w x * ∑ y ∈ A x, w y := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  have h (s : S) : (∑ y ∈ N s x, w y) = ∑ y ∈ A x, if y ∈ N s x then w y else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr (sub s x)]
  simp_rw [h]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro y _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card x y) (hw y)

/-- Level i represents the threshold (i+1)η. Use J s = max_x floor(d s x / η)
for the list of nonempty levels. Repeated vertex sets still occur once per i. -/
def Z (d : S → V → ℝ) (η : ℝ) (s : S) (i : ℕ) : Finset V :=
  univ.filter fun x => i < ⌊d s x/η⌋₊

omit [DecidableEq V] [Fintype S] in
lemma threshold (d : S → V → ℝ) (η : ℝ) (s : S) (i : ℕ)
    (he : 0 < η) (hd : ∀ x, 0 ≤ d s x) (x : V) :
    x ∈ Z d η s i ↔ (↑(i+1 : ℕ) : ℝ)*η ≤ d s x := by
  simp only [Z, mem_filter, mem_univ, true_and, Nat.lt_iff_add_one_le,
    Nat.le_floor_iff (div_nonneg (hd x) he.le), le_div_iff₀ he]

omit [DecidableEq V] in
lemma sum_levels (w : V → ℝ) (d : S → V → ℝ) (η : ℝ) (J : S → ℕ)
    (hJ : ∀ s x, ⌊d s x/η⌋₊ ≤ J s) :
    ∑ s, ∑ i ∈ range (J s), ∑ x ∈ Z d η s i, w x*d s x = layered w d η := by
  unfold layered Z
  apply sum_congr rfl
  intro s _
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h : ((range (J s)).filter fun i => i < ⌊d s x/η⌋₊) = range ⌊d s x/η⌋₊ := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun hh => hh.2, fun hi => ⟨lt_of_lt_of_le hi (hJ s x),hi⟩⟩
  rw [← sum_filter, h, sum_const, card_range, nsmul_eq_mul]

def entropy (b L u : ℝ) := u * Real.log (b/u) / L

/-- Conditional entropy loss when the weight is multiplied by a on the
branch of probability 1/a. No upper bound on a*u occurs. -/
theorem entropy_loss {b L u a : ℝ} (hb : 0 < b) (hu : 0 < u) (ha : 0 < a) :
    entropy b L u - a⁻¹ * entropy b L (a*u) = u * Real.log a / L := by
  unfold entropy
  rw [Real.log_div hb.ne' hu.ne', Real.log_div hb.ne' (mul_pos ha hu).ne',
    Real.log_mul ha.ne' hu.ne']
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  ring

lemma cap_entropy {b L u : ℝ} (hb : 0 < b) (hL : 0 < L) (hu : b < u) :
    entropy b L u ≤ 0 := by
  have hp := hb.trans hu
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le
    (Real.log_nonpos (div_nonneg hb.le hp.le) ((div_le_one hp).mpr hu.le))) hL.le

lemma cost_level {η b L u t : ℝ} (j : ℕ)
    (he : 0 < η) (hb : 0 < b) (hL : 0 < L) (hu : 0 < u) (ht : (j : ℝ)*η ≤ t) :
    entropy b L u - ((2:ℝ)^j)⁻¹ * entropy b L (2^j*u) ≤ (u*t) * (η*L)⁻¹ := by
  rw [entropy_loss hb hu (by positivity), Real.log_pow]
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have m : (j:ℝ)*Real.log 2*η ≤ t := by
    exact le_trans (mul_le_mul_of_nonneg_right
      (show (j:ℝ)*Real.log 2 ≤ j by simpa using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)) he.le) ht
  have aux := mul_le_mul_of_nonneg_left m hu.le
  rw [← div_eq_mul_inv, div_le_div_iff₀ hL (mul_pos he hL)]
  linarith only [mul_le_mul_of_nonneg_right aux hL.le]

/-- Geometric removal costs for all levels of one selected vertex.
The zero-based index i corresponds to j = i+1. -/
theorem removal_cost (J : ℕ) :
    ∑ i ∈ range J, 2 * ((2:ℝ)^(i+1))⁻¹ ≤ 2 := by
  have f (i : ℕ) : 2 * ((2:ℝ)^(i+1))⁻¹ = (2⁻¹ : ℝ)^i := by
    rw [pow_succ, mul_inv_rev, inv_pow]
    ring
  simp_rw [f]
  rw [geom_sum_eq (by norm_num : (2⁻¹:ℝ) ≠ 1)]
  have hp := show (0:ℝ) ≤ (2⁻¹:ℝ)^J by positivity
  rw [div_le_iff_of_neg (by norm_num : (2⁻¹:ℝ) - 1 < 0)]
  linarith

/-- One old constraint's two raw contributions. Its old weight is u.
The support meets the level in k vertices. a = 2^j. -/
def newEnergy (a u : ℝ) (k : ℕ) (tag : Prop) [Decidable tag] : ℝ :=
  (1-a⁻¹) * (if k = 0 then u else 0) +
      a⁻¹ * (if tag then 0 else a^k*u)

theorem drop_constraint {a u r : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hr : 0 < r)
    (k : ℕ) (hk : (k:ℝ) ≤ r) (tag : Prop) [Decidable tag]
    (structural : ¬tag → k ≤ 1) :
    (if tag then (k:ℝ)*u else 0) * r⁻¹ ≤ u - newEnergy a u k tag := by
  unfold newEnergy
  by_cases ht : tag
  · by_cases h0 : k = 0
    · simp [ht,h0]
      linarith [mul_nonneg (inv_nonneg.mpr ha.le) hu]
    · simp only [ite_eq_left ht, ite_eq_right h0, mul_zero, add_zero, sub_zero]
      rw [← div_eq_mul_inv, div_le_iff₀ hr]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hk hu
  · have h01 : k = 0 ∨ k = 1 := by
      have h := structural ht
      omega
    rcases h01 with rfl | rfl
    · simp [ht]
      linarith
    · simp [ht, ← mul_assoc, inv_mul_cancel₀ ha.ne']

/- R is the sum of masses of tagged constraints, counted once per
incidence, even if two constraints have the same support. -/
omit [Fintype V] in
theorem incidence [Fintype E] (w d : V → ℝ) (u : E → ℝ)
    (U : E → Finset V) (T : Finset E) (Z₀ : Finset V)
    (hd : ∀ x, w x * d x = ∑ e ∈ T, if x ∈ U e then u e else 0) :
    ∑ x ∈ Z₀, w x * d x =
      ∑ e, if e ∈ T then ((Z₀ ∩ U e).card:ℝ) * u e else 0 := by
  simp_rw [hd]
  rw [sum_comm, ← sum_filter, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]

/- Gain for a single level using (20). The only hypergraph
inputs are the incidence identity, the rank bound and Lemma 3.10.
The variables R, m, and ℓ equal R_{s,j}, 2^j, and the energy multiplier. -/
omit [Fintype V] in
theorem withdrawal_step [Fintype E] (w d : V → ℝ) (u : E → ℝ)
    (U : E → Finset V) (T : Finset E) (Z₀ : Finset V)
    (j : ℕ) (b η L r ℓ R m : ℝ)
    (hw : ∀ x, 0 < w x) (hu : ∀ e, 0 ≤ u e)
    (hb : 0 < b) (he : 0 < η) (hr : 0 < r) (hL : 0 < L)
    (hℓ : ℓ = 2*r/(η*L)) (hm : m = 2^j)
    (hd : ∀ x, w x * d x = ∑ e ∈ T, if x ∈ U e then u e else 0)
    (hz : ∀ x ∈ Z₀, (j:ℝ)*η ≤ d x)
    (hR : R = ∑ x ∈ Z₀, w x*d x)
    (rank : ∀ e, ((Z₀ ∩ U e).card:ℝ) ≤ r)
    (two : ∀ e, e ∉ T → (Z₀ ∩ U e).card ≤ 1) :
    ℓ/(2*r)*R - 2*m⁻¹ ≤
      -2*m⁻¹ - (∑ x ∈ Z₀, (entropy b L (w x) - m⁻¹ * entropy b L (m*w x))) +
        ℓ*(∑ e, (u e - newEnergy m (u e) (Z₀ ∩ U e).card (e ∈ T))) := by
  have hp : 0 < m := by rw [hm]; positivity
  have loss : (∑ x ∈ Z₀, (entropy b L (w x) - m⁻¹ * entropy b L (m*w x)))
      ≤ R*(η*L)⁻¹ := by
    rw [hm,hR,sum_mul]
    exact sum_le_sum (fun x hx => cost_level j he hb hL (hw x) (hz x hx))
  have gain : R*r⁻¹ ≤ ∑ e, (u e - newEnergy m (u e) (Z₀ ∩ U e).card (e ∈ T)) := by
    rw [hR, incidence w d u U T Z₀ hd, sum_mul]
    exact sum_le_sum (fun e _ => drop_constraint hp (hu e) hr _ (rank e) _ (two e))
  have lp : 0 < ℓ := by rw [hℓ]; positivity
  have eqn : ℓ/(2*r)*R = ℓ*(R*r⁻¹) - R*(η*L)⁻¹ := by
    rw [hℓ]
    field_simp
    ring
  linarith only [eqn, loss, mul_le_mul_of_nonneg_left gain lp.le]

/-- Bound the increase for a surviving avoiding support without calculus.
The identity A^(k+1)-1 = A^k(A-1) + (A^k-1) gives a direct induction. -/
lemma trial_factor (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (k : ℕ) :
    ((1-q)⁻¹)^k - 1 ≤ (k:ℝ) * 2^k * q := by
  have hp : 0 < 1-q := by linarith
  have hi : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have hj : (1-q)⁻¹ - 1 ≤ 2*q := by
    have eqn : (1-q)⁻¹ - 1 = (1-q)⁻¹*q := by field_simp; ring
    rw [eqn]
    exact mul_le_mul_of_nonneg_right hi hq
  induction k with
  | zero => simp
  | succ n ih =>
    have hb := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi n
    have he := mul_le_mul_of_nonneg_left hj (pow_nonneg (inv_nonneg.mpr hp.le) n)
    have hf := mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hq)
    have hg : 0 ≤ (n:ℝ)*2^n*q := by positivity
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [ih,he,hf,hg]

theorem trial_loss {b L u q : ℝ} (hb : 0 < b) (hL : 0 < L) (hu : 0 < u)
    (hq : 0 ≤ q) (hhalf : q ≤ 1/2) :
    entropy b L u - (1-q) * entropy b L (u/(1-q)) ≤ 2*q*u/L := by
  have hp : 0 < 1-q := by linarith
  have he := entropy_loss (L:=L) hb hu (inv_pos.mpr hp)
  rw [inv_inv, ← div_eq_inv_mul] at he
  rw [he]
  apply div_le_div_of_nonneg_right _ hL.le
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ hu.le
  apply le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hp))
  have eqn : (1-q)⁻¹ - 1 = q/(1-q) := by field_simp; ring
  rw [eqn, div_le_iff₀ hp]
  linarith [mul_nonneg hq (sub_nonneg.mpr hhalf)]

/-- The displayed lower bound for a trial follows from four estimates.
saved is old energy minus expected energy. -/
lemma trial_step (q hq loss saved ℓ a m F L : ℝ) (hl : 0 ≤ ℓ)
    (hc : hq ≤ q) (hb : loss ≤ 2*q*m/L) (he : q*m - a*q*F ≤ saved) :
    q + (ℓ-2/L)*q*m - ℓ*a*q*F ≤ 2*q - hq - loss + ℓ*saved := by
  have h := mul_le_mul_of_nonneg_left he hl
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hc,hb,h]

/-- Sum the gains over the actual finite list of withdrawal entries. -/
theorem sum_withdrawal (J : S → ℕ) (R Δ : S → ℕ → ℝ) (c : ℝ)
    (bd : ∀ s, ∀ i ∈ range (J s), c*R s i - 2*((2:ℝ)^(i+1))⁻¹ ≤ Δ s i) :
    c*(∑ s, ∑ i ∈ range (J s), R s i) - 2*Fintype.card S ≤
      ∑ s, ∑ i ∈ range (J s), Δ s i := by
  have count : 2*(Fintype.card S:ℝ) = ∑ _s : S, (2:ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul, mul_comm]
  rw [count, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  apply le_trans (sub_le_sub_left (removal_cost (J s)) _)
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (bd s)

omit [DecidableEq V] in
/-- The two branches of each trial have already been averaged in Δ. -/
theorem sum_trials (w m F Δ : V → ℝ) (ℓ a L : ℝ)
    (bd : ∀ x, w x + (ℓ-2/L)*w x*m x - ℓ*a*w x*F x ≤ Δ x) :
    (∑ x, w x) + (ℓ-2/L)*(∑ x, w x*m x) - ℓ*a*(∑ x, w x*F x) ≤ ∑ x, Δ x := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  simpa [mul_assoc] using bd x

/-- Conditional drift after choosing uniformly from all entries. The
variables g and t stand for the two sums, not their separate means. -/
theorem drift (r K a η ℓ L M R B m I g t N : ℝ) (hr : 0 < r)
    (ha : 0 < a) (hl : 0 < L) (hℓ : 4/L ≤ ℓ) (hm : 0 ≤ M)
    (hN : 0 < N) (hactive : 2*I < m) (hη : a*(K+1)*η=1/(2*r))
    (count : B ≤ (K+1)*η*(r*M+R))
    (hw : ℓ/(2*r)*R - 2*I ≤ g)
    (ht : m + (ℓ-2/L)*M - ℓ*a*B ≤ t) :
    0 < (g+t)/N := by
  have hp := lt_of_lt_of_le (show 0 < (4:ℝ)/L by positivity) hℓ
  have h₁ := mul_le_mul_of_nonneg_left count (mul_pos hp ha).le
  have h₂ : ℓ*a*((K+1)*η*(r*M+R)) = ℓ/2*M + ℓ/(2*r)*R := by
    calc
      _ = ℓ*(a*(K+1)*η)*(r*M+R) := by ring
      _ = _ := by rw [hη]; field_simp
  rw [h₂] at h₁
  have h₃ : 0 ≤ ℓ/2-2/L := by
    simp only [div_eq_mul_inv] at hℓ ⊢
    linarith
  exact div_pos (by linarith only [ht, hw, h₁, hactive, mul_nonneg h₃ hm]) hN

end Withdrawal
end

/- Finite pre-choice configurations. V is the type of available vertices,
S that of selected vertices, and E indexes constraints, not just supports.
A is the graph of forbidden pairs. W x y is the label of the single witness.
The last theorem verifies positive conditional drift from the stated local
geometry, cap and two branch descriptions. No probability space is encoded. -/
open Finset
noncomputable section
namespace Withdrawal
structure Config (V S E : Type) where
  U : E → Finset V
  T : E → Finset S
  A : V → Finset V
  W : V → V → Finset S
  w : V → ℝ

namespace Config
variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E]
    [DecidableEq V] [DecidableEq S] [DecidableEq E]
variable (c : Config V S E)

def u (e : E) := ∏ y ∈ c.U e, c.w y
def P (y z : V) := univ.filter (fun e => y ≠ z ∧ y ∈ c.U e ∧ z ∈ c.U e)
def D (y z : V) := ∑ e ∈ c.P y z, ∏ v ∈ c.U e \ {y,z}, c.w v
def tags (s : S) := univ.filter (fun e => s ∈ c.T e)
def inc (s : S) (x : V) := (c.tags s).filter (fun e => x ∈ c.U e)
def d (s : S) (x : V) := ∑ e ∈ c.inc s x, ∏ v ∈ (c.U e).erase x, c.w v
def N (s : S) (x : V) := (c.A x).filter (fun y => s ∈ c.W x y)
def bad (x : V) := univ.filter (fun e => x ∉ c.U e ∧ 1 < (c.U e ∩ c.A x).card)
def F (x : V) := ∑ e ∈ c.bad x, c.u e
def m (x : V) := ∑ y ∈ c.A x, c.w y
def M := ∑ x, c.w x*c.m x
def Rs (η : ℝ) (s : S) (i : ℕ) := ∑ x ∈ Z c.d η s i, c.w x*c.d s x
def R (η : ℝ) (J : S → ℕ) := ∑ s, ∑ i ∈ range (J s), c.Rs η s i

/-- No loose triangle in a family of expandable sets, with each set
split between available and selected vertices. -/
def Free (X : Finset V → Finset S → Prop) : Prop :=
  ∀ U T B L C H, X U T → X B L → X C H →
    (U ∩ B).card + (T ∩ L).card = 1 →
    (U ∩ C).card + (T ∩ H).card = 1 →
    (B ∩ C).card + (L ∩ H).card = 1 →
    U ∩ B ∩ C = ∅ → T ∩ L ∩ H = ∅ → False

/-- Abstract inputs provided by the witness rule and expandable-set lemma.
expansion of pairs crossing S and V will only be used for withdrawal. -/
structure Geometry (r : ℕ) (X : Finset V → Finset S → Prop) : Prop where
  symA : ∀ x y, y ∈ c.A x ↔ x ∈ c.A y
  loop : ∀ x, x ∉ c.A x
  symW : ∀ x y, y ∈ c.A x → c.W x y = c.W y x
  wit : ∀ x y, y ∈ c.A x → ∃ e, c.U e = {x,y} ∧ c.T e = c.W x y
  rank : ∀ e, (c.U e).card ≤ r
  low : ∀ e, 2 ≤ (c.U e).card
  label : ∀ e, (c.T e).card ≤ r
  expandable : ∀ e, X (c.U e) (c.T e)
  free : Free X

variable {r : ℕ} {X : Finset V → Finset S → Prop}

omit [Fintype V] [Fintype S] [Fintype E] [DecidableEq V] [DecidableEq S] [DecidableEq E] in
lemma pos (hw : ∀ x, 0 < c.w x) (e : E) : 0 ≤ c.u e :=
  prod_nonneg fun v _ => (hw v).le

omit [Fintype V] [Fintype S] [DecidableEq E] in
lemma tag_mass (s : S) (x : V) :
    ∑ e ∈ c.inc s x, c.u e = c.w x*c.d s x := by
  unfold d
  rw [mul_sum]
  exact sum_congr rfl fun e he => (mul_prod_erase (c.U e) c.w (mem_filter.mp he).2).symm

omit [Fintype V] [Fintype S] [DecidableEq E] in
lemma tag_incidence (s : S) (x : V) :
    c.w x*c.d s x = ∑ e ∈ c.tags s, if x ∈ c.U e then c.u e else 0 := by
  rw [← c.tag_mass, inc, sum_filter]

omit [Fintype V] [Fintype S] [DecidableEq S] [DecidableEq E] in
lemma pair_mass {K : ℝ} (hw : ∀ x, 0 < c.w x) (hK : 0 ≤ K)
    (cap : ∀ y z, y ≠ z → c.D y z ≤ K) (y z : V) :
    ∑ e ∈ c.P y z, c.u e ≤ c.w y*K*c.w z := by
  by_cases hh : y = z
  · subst z
    simp [P]
    exact mul_nonneg (mul_nonneg (hw y).le hK) (hw y).le
  have he : ∑ e ∈ c.P y z, c.u e = c.D y z * (c.w y*c.w z) := by
    unfold D
    rw [sum_mul, ← prod_pair hh]
    apply sum_congr rfl
    intro e h
    have hz := (mem_filter.mp h).2.2
    exact (prod_sdiff (f:=c.w) (show ({y,z} : Finset V) ⊆ c.U e by
      intro v hv
      rcases mem_insert.mp hv with rfl | hh
      · exact hz.1
      · obtain rfl := mem_singleton.mp hh
        exact hz.2)).symm
  rw [he]
  have h := mul_le_mul_of_nonneg_right (cap y z hh) (mul_nonneg (hw y).le (hw z).le)
  linarith only [h]

omit [Fintype V] [Fintype S] [Fintype E] in
/-- Inject one witness for each neighbour in B into the constraints in Q. -/
lemma inject_witness (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (x : V) (B : Finset V) (Q : Finset E) (hb : B ⊆ c.A x)
    (hq : ∀ y ∈ B, ∀ e, c.U e = {x,y} → c.T e = c.W x y → e ∈ Q) :
    c.w x * (∑ y ∈ B, c.w y) ≤ ∑ e ∈ Q, c.u e := by
  have ex (y : B) := g.wit x y.val (hb y.property)
  choose f hf using ex
  have hn (y : B) : x ≠ y.val := fun he => g.loop x (he.symm ▸ hb y.property)
  rw [← sum_attach, mul_sum]
  apply sum_le_sum_of_injOn f
  · intro y _ z _ h
    have he : c.U (f y) = c.U (f z) := congrArg c.U h
    rw [(hf y).1, (hf z).1] at he
    have hh : y.val ∈ ({x,z.val} : Finset V) := he ▸ (by simp : y.val ∈ ({x,y.val}:Finset V))
    exact Subtype.ext ((mem_insert.mp hh).resolve_left (hn y).symm |> mem_singleton.mp)
  · intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact hq y.val y.property _ (hf y).1 (hf y).2
  · intro y _
    rw [u, (hf y).1,prod_pair (hn y)]
  · exact fun a _ _ => c.pos hw a

omit [Fintype V] [Fintype S] in
lemma neighbors (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x) (s : S) (x : V) :
    ∑ y ∈ c.N s x, c.w y ≤ c.d s x := by
  apply le_of_mul_le_mul_left _ (hw x)
  rw [← c.tag_mass]
  apply c.inject_witness g hw x _ _ (filter_subset _ _)
  intro y hy e he ht
  have hs := (mem_filter.mp hy).2
  simp [inc,tags,he,ht,hs]

omit [Fintype V] [Fintype S] [Fintype E] [DecidableEq E] in
lemma pair_expands (g : c.Geometry r X) (x y : V) (hy : y ∈ c.A x) :
    X {x,y} (c.W x y) := by
  obtain ⟨e,hu,ht⟩ := g.wit x y hy
  rw [← hu, ← ht]
  exact g.expandable e

omit [Fintype V] [Fintype S] [DecidableEq E] in
/-- Observation 3.12, in its form needed by local_count. -/
lemma cover (g : c.Geometry r X) (x : V) (e : E) (he : e ∈ c.bad x) :
    ∃ s, ∃ y ∈ c.N s x, (∃ z ∈ c.N s x, e ∈ c.P y z) ∨ e ∈ c.inc s y := by
  obtain ⟨hx,hk⟩ := (mem_filter.mp he).2
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp hk
  obtain ⟨hyU,hyA⟩ := mem_inter.mp hy
  obtain ⟨hzU,hzA⟩ := mem_inter.mp hz
  by_cases h : (c.W x y ∩ c.W x z).Nonempty
  · obtain ⟨s,hs⟩ := h
    obtain ⟨hsy,hsz⟩ := mem_inter.mp hs
    exact ⟨s,y,mem_filter.mpr ⟨hyA,hsy⟩,Or.inl ⟨z,mem_filter.mpr ⟨hzA,hsz⟩,
      mem_filter.mpr ⟨mem_univ _,hyz,hyU,hzU⟩⟩⟩
  by_cases t : (c.W x y ∩ c.T e).Nonempty
  · obtain ⟨s,hs⟩ := t
    obtain ⟨hsy,ht⟩ := mem_inter.mp hs
    exact ⟨s,y,mem_filter.mpr ⟨hyA,hsy⟩,Or.inr (by simp [inc,tags,hyU,ht])⟩
  by_cases u : (c.W x z ∩ c.T e).Nonempty
  · obtain ⟨s,hs⟩ := u
    obtain ⟨hsz,ht⟩ := mem_inter.mp hs
    exact ⟨s,z,mem_filter.mpr ⟨hzA,hsz⟩,Or.inr (by simp [inc,tags,hzU,ht])⟩
  have w1 := not_nonempty_iff_eq_empty.mp h
  have w2 := not_nonempty_iff_eq_empty.mp t
  have w3 := not_nonempty_iff_eq_empty.mp u
  have i1 : ({x,y} : Finset V) ∩ {x,z} = {x} := by
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    aesop
  have i2 : ({x,y} : Finset V) ∩ c.U e = {y} := by
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    aesop
  have i3 : ({x,z} : Finset V) ∩ c.U e = {z} := by
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    aesop
  exfalso
  apply g.free _ _ _ _ _ _ (c.pair_expands g _ _ hyA) (c.pair_expands g _ _ hzA) (g.expandable e)
  · simp [i1,w1]
  · simp [i2,w2]
  · simp [i3,w3]
  · rw [i1]
    ext a
    simp
    aesop
  · simp [w1]

/-- Lemma 3.13 with products, witness multiplicities, thresholds and the
two intersection cases. Only nonempty levels need appear in R. -/
theorem count (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x) (η K : ℝ)
    (he : 0 < η) (hK : 0 ≤ K) (cap : ∀ y z, y ≠ z → c.D y z ≤ K)
    (J : S → ℕ) (hJ : ∀ s x, ⌊c.d s x/η⌋₊ ≤ J s) :
    ∑ x, c.w x*c.F x ≤ (K+1)*η*((r:ℝ)*c.M + c.R η J) := by
  have sym (s : S) (x y : V) : y ∈ c.N s x ↔ x ∈ c.N s y := by
    by_cases h : y ∈ c.A x
    · simp [N,h,(g.symA x y).mp h,g.symW x y h]
    · simp [N,h,mt (g.symA x y).mpr h]
  have many (x y : V) :
      ((univ.filter fun s => y ∈ c.N s x).card : ℝ) ≤ r := by
    by_cases h : y ∈ c.A x
    · obtain ⟨e,hu,ht⟩ := g.wit x y h
      have hi : (univ.filter fun s => y ∈ c.N s x) = c.T e := by
        ext a
        simp [N,h,ht]
      rw [hi]
      exact Nat.cast_le.mpr (g.label e)
    · simp [N,h]
  have h0 := fun x => (hw x).le
  have nb := c.neighbors g hw
  have base := witness_mass c.w c.N c.A (r:ℝ) h0 (fun s x => filter_subset _ _) many
  have bound (x : V) : c.F x ≤ ∑ s, ∑ y ∈ c.N s x, c.w y*(K*c.d s x+c.d s y) :=
    local_count x K hK c.w h0 c.u (c.pos hw) c.N c.d (c.bad x) c.P c.inc
      (c.pair_mass hw hK cap) (fun s y => (c.tag_mass s y).le) (fun s => nb s x) (c.cover g x)
  have hr : c.R η J = layered c.w c.d η := sum_levels c.w c.d η J hJ
  rw [hr]
  exact aggregate c.w c.F c.N c.d K η r c.M hK he h0 sym nb base bound

end Config
end Withdrawal
end

open Finset
noncomputable section
namespace Withdrawal.Config
variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E]
    [DecidableEq V] [DecidableEq S] [DecidableEq E]
variable (c : Config V S E) {r : ℕ} {X : Finset V → Finset S → Prop}

omit [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E] in
lemma prod_cap (A : Finset V) (b : ℝ) (hw : ∀ x, 0 < c.w x)
    (hb : ∀ x, c.w x ≤ b) (hb' : b ≤ 1) (hne : A.Nonempty) :
    ∏ x ∈ A, c.w x ≤ b := by
  have small (B : Finset V) : ∏ x ∈ B, c.w x ≤ 1 := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert h B hB ih =>
      rw [prod_insert hB]
      calc
        _ ≤ c.w h * 1 := mul_le_mul_of_nonneg_left ih (hw h).le
        _ ≤ 1 := by rw [mul_one]; exact (hb h).trans hb'
  obtain ⟨v,hv⟩ := hne
  rw [← mul_prod_erase _ _ hv]
  exact (mul_le_of_le_one_right (hw v).le (small _)).trans (hb _)

omit [Fintype V] [Fintype S] [DecidableEq E] in
lemma dn (hw : ∀ x, 0 < c.w x) (s : S) (x : V) : 0 ≤ c.d s x :=
  sum_nonneg fun _ _ => prod_nonneg fun y _ => (hw y).le

/- In the manuscript more than K distinct records containing x with s
in the label force the original pair sx to be heavy, hence expandable. -/
omit [Fintype S] [DecidableEq E] in
lemma two (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (b η K : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < η)
    (small : K*b < η) (hc : ∀ v, c.w v ≤ b)
    (cross : ∀ s x, K < ((c.inc s x).card:ℝ) → X {x} {s}) (s : S) (i : ℕ)
    (e : E) (ht : e ∉ c.tags s) : (Z c.d η s i ∩ c.U e).card ≤ 1 := by
  have large (x : V) (hx : x ∈ Z c.d η s i) : X {x} {s} := by
    apply cross
    by_contra! hn
    have hh := (threshold c.d η s i he (c.dn hw s) x).mp hx
    have hge : (1:ℝ) ≤ ↑(i+1:ℕ) := by exact_mod_cast Nat.succ_pos i
    have ha : η ≤ c.d s x := (le_mul_of_one_le_left he.le hge).trans hh
    have hprod (a : E) (h : a ∈ c.inc s x) : ∏ v ∈ (c.U a).erase x, c.w v ≤ b := by
      refine c.prod_cap _ _ hw hc hb' ?_
      rw [← one_le_card, card_erase_of_mem (mem_filter.mp h).2]
      have := g.low a
      omega
    have ub : c.d s x ≤ K*b := by
      refine le_trans (sum_le_card_nsmul _ _ b hprod) ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn hb.le
    exact (not_le.mpr small) (ha.trans ub)
  have hs : s ∉ c.T e := by simpa [tags] using ht
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨hxz,hxu⟩ := mem_inter.mp hx
  obtain ⟨hyz,hyu⟩ := mem_inter.mp hy
  by_contra hxy
  have i1 : ({x} : Finset V) ∩ {y} = ∅ := by ext a; simp; aesop
  have i2 : ({x} : Finset V) ∩ c.U e = {x} := by ext a; simp; aesop
  have i3 : ({y} : Finset V) ∩ c.U e = {y} := by ext a; simp; aesop
  have i4 : ({s} : Finset S) ∩ c.T e = ∅ := by ext a; simp; aesop
  apply g.free _ _ _ _ _ _ (large x hxz) (large y hyz) (g.expandable e)
  · simp [i1]
  · simp [i2,i4]
  · simp [i3,i4]
  · simp [i1]
  · simp [i4]

/-- The raw conditional gain for entry (s,i+1). -/
def withdraw (b η L ℓ : ℝ) (s : S) (i : ℕ) :=
  let m := (2:ℝ)^(i+1)
  let A := Z c.d η s i
  (-2*m⁻¹) - (∑ x ∈ A, (entropy b L (c.w x) - m⁻¹ * entropy b L (m*c.w x))) +
    ℓ*(∑ e, (c.u e - newEnergy m (c.u e) (A ∩ c.U e).card (e ∈ c.tags s)))

omit [Fintype S] in
theorem withdraw_bound (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (b η K L ℓ : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < η)
    (small : K*b < η) (hc : ∀ v, c.w v ≤ b)
    (cross : ∀ s x, K < ((c.inc s x).card:ℝ) → X {x} {s})
    (hr : 0 < (r:ℝ)) (hL : 0 < L) (hℓ : ℓ = 2*r/(η*L)) (s : S) (i : ℕ) :
    ℓ/(2*r)*c.Rs η s i - 2*((2:ℝ)^(i+1))⁻¹ ≤ c.withdraw b η L ℓ s i := by
  have rank (e : E) : ((Z c.d η s i ∩ c.U e).card:ℝ) ≤ r :=
    Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (g.rank e))
  exact withdrawal_step c.w (c.d s) c.u c.U (c.tags s) (Z c.d η s i)
    (i+1) b η L r ℓ (c.Rs η s i) (2^(i+1)) hw (c.pos hw) hb he hr hL hℓ
    rfl (c.tag_incidence s) (fun x hx => (threshold c.d η s i he (c.dn hw s) x).mp hx)
    rfl rank (c.two g hw b η K hb hb' he small hc cross s i)

def pairs (x : V) := univ.filter fun e => x ∈ c.U e ∧ (c.U e).card = 2

/-- Expected contribution before the final discards and replacements.
If x is absent, the exponent is zero at k = 0 and k = 1. For k > 0 it
is k-1 because only rejection contributes, with probability 1-w x. -/
def trialEnergy (x : V) (e : E) :=
  if x ∈ c.U e then
    if (c.U e).card = 2 ∨ (c.U e ∩ c.A x).Nonempty then 0
    else c.w x * ∏ y ∈ (c.U e).erase x, c.w y
  else ((1-c.w x)⁻¹)^((c.U e ∩ c.A x).card-1) * c.u e

def trial (b L ℓ : ℝ) (x : V) :=
  2*c.w x - entropy b L (c.w x) -
    (∑ y ∈ c.A x, (entropy b L (c.w y) -
      (1-c.w x) * entropy b L (c.w y/(1-c.w x)))) +
    ℓ*(∑ e, (c.u e - c.trialEnergy x e))

def a (r : ℕ) : ℝ := r*2^r

omit [Fintype V] [Fintype S] in
lemma trial_each (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x) (hh : ∀ v, c.w v ≤ 1/2)
    (x : V) (e : E) :
    (if e ∈ c.pairs x then c.u e else 0) - a r*c.w x*(if e ∈ c.bad x then c.u e else 0)
      ≤ c.u e - c.trialEnergy x e := by
  by_cases hx : x ∈ c.U e
  · by_cases he : (c.U e).card = 2
    · simp [trialEnergy,pairs,bad,hx,he]
    · by_cases ha : (c.U e ∩ c.A x).Nonempty
      · simpa [trialEnergy,pairs,bad,hx,he,ha] using c.pos hw e
      · simp [trialEnergy,pairs,bad,hx,he,ha,mul_prod_erase _ _ hx,u]
  let k := (c.U e ∩ c.A x).card
  by_cases hb : 1 < k
  · have h1 : k-1 ≤ r :=
      (Nat.sub_le k 1).trans ((card_le_card inter_subset_left).trans (g.rank e))
    have h2 : (↑(k-1:ℕ):ℝ) * 2^(k-1) ≤ a r := by
      unfold a
      exact mul_le_mul (Nat.cast_le.mpr h1) (pow_le_pow_right₀ (by norm_num) h1)
        (by positivity) (by positivity)
    have h3 := (trial_factor _ (hw x).le (hh x) (k-1)).trans
      (mul_le_mul_of_nonneg_right h2 (hw x).le)
    have h4 := mul_le_mul_of_nonneg_right h3 (c.pos hw e)
    have he : e ∈ c.bad x := mem_filter.mpr ⟨mem_univ _,hx,hb⟩
    have hp : e ∉ c.pairs x := by simp [pairs,hx]
    rw [ite_eq_right hp,ite_eq_left he,trialEnergy,ite_eq_right hx]
    unfold k at h4
    linarith only [h4]
  · have hz : k-1 = 0 := by omega
    unfold k at hz hb
    simp [pairs,bad,hx,hb,trialEnergy,hz]

omit [Fintype V] [Fintype S] in
theorem trial_energy (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (hh : ∀ v, c.w v ≤ 1/2) (x : V) :
    c.w x*c.m x - a r*c.w x*c.F x ≤ ∑ e, (c.u e - c.trialEnergy x e) := by
  have hj : c.w x*c.m x ≤ ∑ e ∈ c.pairs x, c.u e := by
    apply c.inject_witness g hw x (c.A x) (c.pairs x) (Subset.refl _)
    intro y hy e he _
    have hn : x ≠ y := fun eq => g.loop x (eq.symm ▸ hy)
    simp [pairs,he,card_pair hn]
  have hi := sum_le_sum (s:=univ) (fun e _ => c.trial_each g hw hh x e)
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,← mul_sum,sum_ite_mem,univ_inter] at hi
  exact le_trans (sub_le_sub_right hj _) hi

omit [Fintype V] [Fintype S] in
theorem trial_bound (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (hh : ∀ v, c.w v ≤ 1/2) (b L ℓ : ℝ) (hb : 0 < b) (hL : 0 < L) (hℓ : 0 ≤ ℓ)
    (hlow : ∀ x, Real.log (b/c.w x) ≤ L) (x : V) :
    c.w x + (ℓ-2/L)*c.w x*c.m x - ℓ*a r*c.w x*c.F x ≤ c.trial b L ℓ x := by
  apply trial_step _ _ _ _ _ _ _ _ _ hℓ _ _ (c.trial_energy g hw hh x)
  · unfold entropy
    rw [div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left (hlow x) (hw x).le
  · unfold m
    rw [mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_le_sum
    intro y _
    rw [← div_eq_mul_inv]
    exact trial_loss hb hL (hw y) (hw x).le (hh x)

/-- Conditional version of Lemma 4.4. Use the list with J s entries for s,
numbered here from 0 to J s - 1. W and T are the conditional expected gains
after cleanup, for the withdrawal and trial entries respectively. The last
two inputs say that cleanup does not decrease either raw expected gain.
No positivity of an individual entry is assumed. -/
theorem positive (g : c.Geometry r X) (hw : ∀ x, 0 < c.w x)
    (b η K L ℓ : ℝ) (hb : 0 < b) (hb' : b ≤ 1/2) (he : 0 < η)
    (hK : 0 ≤ K) (small : K*b < η) (hc : ∀ v, c.w v ≤ b)
    (cap : ∀ y z, y ≠ z → c.D y z ≤ K)
    (cross : ∀ s x, K < ((c.inc s x).card:ℝ) → X {x} {s})
    (hr : 0 < (r:ℝ)) (hL : 0 < L) (hℓ : ℓ = 2*r/(η*L))
    (h4 : 4/L ≤ ℓ) (hη : a r*(K+1)*η = 1/(2*r))
    (hlow : ∀ x, Real.log (b/c.w x) ≤ L)
    (J : S → ℕ) (hJ : ∀ s x, ⌊c.d s x/η⌋₊ ≤ J s)
    (active : 2*(Fintype.card S:ℝ) < ∑ x, c.w x)
    (W : S → ℕ → ℝ) (T : V → ℝ)
    (cw : ∀ s, ∀ i ∈ range (J s), c.withdraw b η L ℓ s i ≤ W s i)
    (ct : ∀ x, c.trial b L ℓ x ≤ T x) :
    0 < ((∑ s, ∑ i ∈ range (J s), W s i) + ∑ x, T x) /
        ((Fintype.card V:ℝ) + ∑ s, (J s:ℝ)) := by
  have hl : 0 < ℓ := by rw [hℓ]; positivity
  have ha : 0 < a r := by unfold a; positivity
  have hm : 0 ≤ c.M := sum_nonneg fun x _ =>
    mul_nonneg (hw x).le (sum_nonneg fun y _ => (hw y).le)
  have hN : 0 < (Fintype.card V:ℝ) + ∑ s, (J s:ℝ) := by
    have : Nonempty V := by
      by_contra! h
      have h0 : (∑ x, c.w x) = 0 := by simp
      rw [h0] at active
      exact (not_lt.mpr (by positivity)) active
    positivity
  have hc0 := c.count g hw η K he hK cap J hJ
  have hw0 := sum_withdrawal J (c.Rs η) W (ℓ/(2*r))
    (fun s i hi => (c.withdraw_bound g hw b η K L ℓ hb (by linarith) he small hc cross
      hr hL hℓ s i).trans (cw s i hi))
  have ht0 := sum_trials c.w c.m c.F T ℓ (a r) L
    (fun x => (c.trial_bound g hw (fun v => (hc v).trans hb') b L ℓ hb hL hl.le hlow x).trans (ct x))
  exact drift r K (a r) η ℓ L c.M (c.R η J) (∑ x, c.w x*c.F x)
    (∑ x, c.w x) (Fintype.card S) _ _ _ hr ha hL h4 hm hN active hη hc0 hw0 ht0

end Withdrawal.Config
end
