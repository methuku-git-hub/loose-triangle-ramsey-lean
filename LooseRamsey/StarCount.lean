module
public import LooseRamsey.Split
public import LooseRamsey.LineCount

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey.Stars

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y]
  {G : V → Finset V} {t r l D d m N : ℕ}

def wt (B : Finset X) (x : X) : ℝ := if x ∈ B then 1 / (B.card:ℝ) else 0
def hit (S B : Finset X) (r : ℕ) (x : X) := r ≤ (S ∩ B).card ∧ x ∈ S ∩ B
def load (S B : Finset X) (r : ℕ) := if r ≤ (S ∩ B).card then (S ∩ B).card else 0

lemma total {B : Finset X} (h : B.Nonempty) : ∑ x, wt B x = 1 := by
  simp only [wt,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (card_pos.mpr h).ne']

lemma misses (S B : Finset X) (r : ℕ) (h : B.Nonempty) (u : B.card ≤ D) :
    (∑ x, if hit S B r x then 0 else wt B x) ≤ exp (-(load S B r:ℝ) / D) := by
  have p := card_pos.mpr h
  have dp := p.trans_le u
  by_cases h1 : r ≤ (S ∩ B).card
  · have a : (∑ x, if hit S B r x then 0 else wt B x) +
        (∑ x, if x ∈ S ∩ B then 1 / (B.card:ℝ) else 0) = 1 := by
      rw [←sum_add_distrib]
      conv_rhs => rw [←total h]
      apply sum_congr rfl
      intro x _
      by_cases b : x ∈ S ∩ B
      · simp [hit,h1,b,wt,(mem_inter.mp b).2]
      · simp only [hit,h1,true_and,ite_eq_right b,add_zero]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at a
    unfold load
    rw [ite_eq_left h1,neg_div]
    apply le_trans _ (add_one_le_exp _)
    have j := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (S ∩ B).card)
      (show (0:ℝ) < B.card by exact_mod_cast p) (Nat.cast_le.mpr u)
    rw [←mul_div_assoc,mul_one] at a
    linarith
  · simp only [hit,h1,false_and,ite_false,load,total h,Nat.cast_zero,neg_zero,zero_div,exp_zero,le_refl]

lemma miss_all (B : Y → Finset X) (S : Finset X)
    (bound : ∀ i, (B i).Nonempty ∧ (B i).card ≤ D)
    (cover : ∑ i, (S ∩ B i).card = t*d)
    (count : Fintype.card Y ≤ 2*N*m) (budget : 4*r*N*m ≤ d*t)
    (chunk : D*m ≤ 2*d) (pD : 0 < D) :
    (∏ i, ∑ x, if hit S (B i) r x then 0 else wt (B i) x) ≤ exp (-((m:ℝ)*t/4)) := by
  have good : t*d ≤ 2 * ∑ i, load S (B i) r := by
    have each : t*d ≤ ∑ i, (load S (B i) r + r) := by
      rw [←cover]
      apply sum_le_sum
      intro i _
      unfold load
      split <;> omega
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at each
    have small : 2 * (Fintype.card Y * r) ≤ t*d := by
      apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r count))
      rw [mul_comm t d]
      apply le_trans _ budget
      exact le_of_eq (by ring)
    omega
  have calc1 : (m*t)*D ≤ 4 * ∑ i, load S (B i) r := by
    calc
      _ = t*(D*m) := by ring
      _ ≤ t*(2*d) := Nat.mul_le_mul_left _ chunk
      _ = 2*(t*d) := by ring
      _ ≤ 2*(2*∑ i, load S (B i) r) := Nat.mul_le_mul_left _ good
      _ = _ := by ring
  apply (prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => by unfold wt;split_ifs <;> positivity)
    (fun i _ => misses S (B i) r (bound i).1 (bound i).2)).trans
  rw [←exp_sum]
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,←div_eq_mul_inv,←div_eq_mul_inv,sum_neg_distrib,neg_div,exp_le_exp,neg_le_neg_iff,
    div_le_div_iff₀ (by norm_num : (0:ℝ)<4) (by positivity),mul_comm _ (4:ℝ)]
  exact_mod_cast calc1

lemma pick_edge {B : Finset X} {x : X} (pr : 0 < r) (h : r ≤ B.card) (m : x ∈ B) :
    ∃ e : Finset X, e.card = r ∧ e ⊆ B ∧ x ∈ e := by
  obtain ⟨e,a,b⟩ := exists_subset_card_eq (show r-1 ≤ (B.erase x).card from by
    rw [card_erase_of_mem m];omega)
  refine ⟨insert x e,?_,insert_subset m (a.trans (erase_subset _ _)),mem_insert_self _ _⟩
  rw [card_insert_of_notMem (fun h => notMem_erase _ _ (a h))]
  omega

end LooseRamsey.Stars

namespace LooseRamsey.Stars
variable {N r l d t m : ℕ}

theorem finite (G : Fin N → Finset (Fin N)) (hg : GirthAbove G (2*l))
    (pr : 0 < r) (pl : 0 < l) (n2 : 2 ≤ N) (pt : 0 < t)
    (edges : 2*N*d ≤ ∑ v, (G v).card)
    (logn : 8*log N ≤ (m:ℝ)) (budget : 4*r*N*m ≤ d*t) :
    ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧ ¬NontrivialBerge H l ∧
      ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := by
  have n1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from n2)
  have pm : 0 < m := by exact_mod_cast (show (0:ℝ)<m from lt_of_lt_of_le
    (mul_pos (by norm_num) (log_pos n1)) logn)
  by_cases large : t ≤ N
  case neg =>
    refine ⟨∅,by simp,?_,?_⟩
    · rintro ⟨C,U,a,b,⟨s,h,_⟩,_⟩
      have := card_le_card s
      simp only [card_empty] at this
      omega
    · intro S h
      have z := card_le_univ S
      rw [Fintype.card_fin] at z
      omega
  have md : m ≤ d := by
    apply le_of_mul_le_mul_right _ pt
    calc
      m*t ≤ m*N := Nat.mul_le_mul_left _ large
      _ = 1*N*m := by ring
      _ ≤ 4*r*N*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := budget
  have pd := pm.trans_le md
  let D := d/m+1
  have pD : 0 < D := Nat.succ_pos _
  have c : D*m ≤ 2*d := by
    unfold D
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self d m
    omega
  have dm : d ≤ D*m := by
    unfold D
    rw [Nat.succ_mul,mul_comm]
    have := Nat.mod_lt d pm
    have := Nat.mod_add_div d m
    omega
  obtain ⟨Y,fY,de,P,hP,cy,inc⟩ := split G (Fintype.card_fin _) pd edges pD
  have bound : Fintype.card Y ≤ 2*N*m := by
    apply le_of_mul_le_mul_right _ pD
    apply cy.trans
    calc
      _ ≤ N*(D*m) + N*(D*m) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ dm)
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pm))
      _ = _ := by ring
  let sets := powersetCard t (univ : Finset (Fin N))
  let test := fun (s : ↥sets) i x => hit s.val (P.block i) r x
  have ms : (∑ s : ↥sets, ∏ i, ∑ x, if test s i x then (0:ℝ) else wt (P.block i) x) < 1 := by
    have each (s : ↥sets) : (∏ i, ∑ x, if test s i x then (0:ℝ) else wt (P.block i) x)
        ≤ exp (-((m:ℝ)*t/4)) := by
      apply miss_all _ _ hP _ bound budget c pD
      rw [inc,(mem_powersetCard.mp s.property).2]
    have ns : (Fintype.card ↥sets:ℝ) ≤ (N:ℝ)^t := by
      unfold sets
      rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow N t
    apply lt_of_le_of_lt (sum_le_sum (fun s _ => each s))
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ns (exp_pos _).le)
    rw [show (N:ℝ)^t = exp (t*log N) by rw [exp_nat_mul,exp_log (by linarith : (0:ℝ)<N)],
      ←exp_add,exp_lt_one_iff]
    have tp : (0:ℝ) < t := by exact_mod_cast pt
    linarith only [mul_le_mul_of_nonneg_right logn tp.le,mul_pos tp (log_pos n1)]
  obtain ⟨f,hitall⟩ := Higher.simultaneous (Ω:=fun _ : Y => Fin N)
    (fun i => wt (P.block i)) test (fun i x => by unfold wt;split <;> positivity)
    (fun i => total (hP i).1) ms
  refine ⟨P.star r f,fun _ he => (mem_filter.mp he).2.1,free P pl hg f,?_⟩
  intro S sz h
  obtain ⟨i,hr,hm⟩ := hitall ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  obtain ⟨e,he,sub,mx⟩ := pick_edge pr hr hm
  exact h e (mem_filter.mpr ⟨mem_univ _,he,i,sub.trans inter_subset_right,mx⟩)
    (sub.trans inter_subset_left)

end LooseRamsey.Stars
