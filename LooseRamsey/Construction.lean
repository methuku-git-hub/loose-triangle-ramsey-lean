module

public import LooseRamsey.LineTest

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

open Directions
variable {s d r : ℕ}
def target (s d r q : ℕ) := 16*r*bound s d r*q^2
def vertices (s d q : ℕ) := pop s d * (s^4)^2*q^3

/-- The finite form. Every choice on a line is sampled as a single draw.
Coordinates of these draws on different lines are independent. -/
theorem finite (F : Type) [Field F] [Fintype F] (r3 : 3 ≤ r)
    (ps : 0 < s) (A : Core s d r) (t : ℕ) (ht : 1 < (t:ℝ))
    (logsize : 128*log t ≤ (pop s d:ℝ)/(s^4:ℕ))
    (small : 2*(number s d * (8*r*bound s d r)+1) ≤ Fintype.card F)
    (num : vertices s d (Fintype.card F) ≤ t^2)
    (fit : target s d r (Fintype.card F) ≤ t) :
    ∃ H : LooseRamsey.Family (Vert F s d), (∀ e ∈ H, e.card = r) ∧ LooseRamsey.Free H ∧
      ∀ S : Finset (Vert F s d), S.card = t → ¬ LooseRamsey.Indept H S := by
  let : NeZero s := ⟨ps.ne'⟩
  let m := target s d r (Fintype.card F)
  let q := qR F
  let K := bound s d r
  have pK : 0 < bound s d r := by unfold bound mult cost pop; positivity
  have pr : 0 < r := by omega
  have nj : Fintype.card (Ix s d) ≤ Fintype.card F := by
    rw [cardIx]
    have h : number s d ≤ number s d * (8*r*bound s d r) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le nj
  let sets := ((univ : Finset (Vert F s d)).powersetCard m).filter A.Clean
  let k (u : ↥sets) (l : Line F) : ℝ := (onLine Prod.fst u.val l).card
  let wt (_ : Line F) (_ : Draw F s d r) := 1 / (Fintype.card (Draw F s d r):ℝ)
  let test (u : ↥sets) (l : Line F) (w : Draw F s d r) := Hit e u.val l w
  have norm (l) : ∑ w, wt l w = 1 := by
    have p : (0:ℝ) < Fintype.card (Draw F s d r) := posDraw r3 ps
    rw [show wt l = fun _ => 1 / (Fintype.card (Draw F s d r):ℝ) by rfl,
      sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self p.ne']
  have mm : (m:ℝ) = 16*r*K*q^2 := by unfold m target K q qR; push_cast; rfl
  have lines : (Fintype.card (Line F):ℝ) = q^3 := by
    simp [Line,q,qR];ring
  have count : (Fintype.card ↥sets : ℝ) ≤ ((t:ℝ)^2)^m := by
    have a : Fintype.card ↥sets ≤ (t^2)^m := by
      rw [Fintype.card_coe]
      unfold sets
      apply (card_filter_le _ _).trans
      rw [card_powersetCard,card_univ,cardV]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left num _)
    exact_mod_cast a
  have var (u : ↥sets) : ∑ l, (k u l - 16*r*K)^2 ≤ 2*q*K*(16*r*K*q^2) := by
    obtain ⟨m1,g⟩ := mem_filter.mp u.property
    have h := var_set Prod.fst u.val K (A.limit u.val g)
    have pq : 0 < q := by unfold q qR; positivity
    rw [(mem_powersetCard.mp m1).2,mm,show (16*(r:ℝ)*K*q^2) / qR F ^ 2 = 16*(r:ℝ)*K from
      mul_div_cancel_right₀ _ (pow_ne_zero 2 pq.ne')] at h
    exact h
  have hq : 0 < q := by unfold q qR;positivity
  have est (u : ↥sets) (l) (h : 8*(r:ℝ)*K ≤ k u l) :=
    line_test e r3 ps (A.limit u.val (mem_filter.mp u.property).2) (l:=l) h small
  have dp : 0 < (pop s d:ℝ) := by unfold pop;positivity
  have logbound : 64 / (1/2:ℝ) * log t ≤ (pop s d:ℝ)/(s^4:ℕ) := by
    rw [show (64:ℝ)/(1/2)=128 by norm_num];exact logsize
  obtain ⟨f,hit⟩ := global_choice (Ω:=fun _ => Draw F s d r) q K r (pop s d) (s^4:ℕ) (1/2) t m
    k wt test (fun _ _ => by unfold wt;positivity) norm (Nat.cast_pos.mpr pK) hq
    (by exact_mod_cast (show 1 ≤ r by omega)) dp (by positivity) (by norm_num)
    ht mm logbound lines count var est
  refine ⟨finalGraph A e f,fun _ h => (mem_filter.mp h).2.1,finalFree A e f,?_⟩
  intro S size ind
  obtain ⟨T,sub,len⟩ := exists_subset_card_eq (fit.trans_eq size.symm)
  have it : LooseRamsey.Indept (finalGraph A e f) T := fun Z h hZ => ind Z h (hZ.trans sub)
  have member : T ∈ sets := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,len⟩,inner_clean A e f T it⟩
  obtain ⟨l,good⟩ := hit ⟨T,member⟩
  exact not_ind A e r3 f T l good it
end Higher
