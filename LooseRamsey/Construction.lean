module

public import LooseRamsey.Blocks
public import LooseRamsey.LineTest

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

/-! # Summing over lines and over potential independent sets -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Directions Chance
variable {F : Type} [Field F] [Fintype F] {s d r n m t : ℕ}

theorem scaling (D h γ r q K B n m : ℝ)
    (kp : K = γ*D*h) (bp : B = D*h^2)
    (np : n = B*q^3) (mp : m = 16*r*K*q^2) :
    n^2 * (16*r*γ)^3 * D = m^3*h := by
  rw [np,mp,kp,bp]
  ring

lemma through_count (p : Point F) :
    (univ.filter fun l : Line F => On l p).card = Fintype.card F := by
  let lines (a : F) : Line F := (a,p.2.1-a*p.1,p.2.2-a^2*p.1)
  have inj : Function.Injective lines := fun _ _ h => congrArg Prod.fst h
  have eq : (univ.filter fun l : Line F => On l p) = univ.image lines := by
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have k : On (lines l.1) p := by simp [On,lines]
      exact ⟨l.1,same k h rfl⟩
    · rintro ⟨a,rfl⟩
      simp [On,lines]
  rw [eq,card_image_of_injective _ inj,card_univ]

def points (S : Finset (Vert F s d)) (l : Line F) := S.filter fun v => On l v.1
def mass (r : ℕ) (S : Finset (Vert F s d)) (l : Line F) : ℝ :=
  if 8*r*bound s d r ≤ (points S l).card then (points S l).card else 0

lemma line_mass (S : Finset (Vert F s d))
    (sz : S.card = 16*r*bound s d r*(Fintype.card F)^2) :
    (Fintype.card F:ℝ)*S.card/2 ≤ ∑ l, mass r S l := by
  have incid : ∑ l, (points S l).card = S.card * Fintype.card F := by
    unfold points
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [←card_filter,through_count]
    simp
  have each (l) : ((points S l).card:ℝ) ≤ mass r S l + 8*r*(bound s d r:ℝ) := by
    unfold mass
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [zero_add]
      exact_mod_cast (not_le.mp h).le
  have k := sum_le_sum (s:=univ) (fun l _ => each l)
  have num : Fintype.card (Line F) = (Fintype.card F)^3 := by
    simp [Line,Fintype.card_prod];ring
  rw [←Nat.cast_sum,incid,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,num,sz] at k
  rw [sz];push_cast at *
  linarith only [k]

variable [NeZero s] [NeZero n]
lemma all_lines (e : F ↪ Ix s d × Fin n) (r3 : 3 ≤ r)
    (S : Finset (Vert F s d))
    (lim : ∀ z, (S.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4)
    (classSize : number s d*n ≤ 2*Fintype.card F)
    (wide : 2*(number s d*(8*r*bound s d r)+1) ≤ Fintype.card F)
    (sz : S.card = 16*r*bound s d r*(Fintype.card F)^2) :
    Pr (fun a : Line F → Draw F s d r n => ∀ l, ¬Hit e S l (a l)) ≤
      exp (-(number s d * (S.card:ℝ) / (16*r*Fintype.card (Fiber s d)))) := by
  let c := (number s d:ℝ) / (8*r*Fintype.card F*Fintype.card (Fiber s d))
  have cn : 0 ≤ c := by unfold c;positivity
  have per (l : Line F) :
      Pr (fun w : Draw F s d r n => ¬Hit e S l w) ≤ exp (-(c*mass r S l)) := by
    unfold mass
    split
    next big =>
      apply (line_test e r3 S l lim classSize wide big).trans_eq
      rw [div_mul_eq_mul_div];rfl
    next =>
      rw [mul_zero,neg_zero,exp_zero]
      exact pr_le _
  rw [pr_box (fun l w => ¬Hit e S l w)]
  apply (prod_le_prod₀ (fun _ _ => pr_nn _) (fun i _ => per i)).trans
  rw [←exp_sum,sum_neg_distrib,←mul_sum]
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply le_trans _ (mul_le_mul_of_nonneg_left (line_mass S sz) cn)
  have rp : 0 < r := by omega
  unfold c
  exact le_of_eq (by field_simp;ring)

/-- A union bound over all internally independent m-sets. -/
lemma hit_all {Ω V : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (B : Finset (Finset V)) (E : Finset V → Ω → Prop)
    (count : B.card ≤ (t^2)^m) (ht : 1 < (t:ℝ)) (mp : 0 < m)
    (miss : ∀ S ∈ B, Pr (E S) ≤ exp (-(4*m*log t))) :
    ∃ a, ∀ S ∈ B, ¬ E S a := by
  by_contra! h
  have no : 1 ≤ ∑ S ∈ B, prob (uniform Ω) (E S) := by
    have one : prob (uniform Ω) (fun _ => True) = 1 := by simp [prob,uniform_sum]
    exact one.symm.trans_le (cover unn _ B E (fun a _ => h a))
  have k := no.trans (sum_le_sum miss)
  rw [sum_const,nsmul_eq_mul] at k
  have many := k.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr count)
    (exp_pos _).le)
  have tp : 0 < (t:ℝ) := by linarith
  have eq : (((t^2)^m:ℕ):ℝ) = exp (m*(2*log t)) := by
    rw [exp_nat_mul,show (2:ℝ) * log t = log t + log t by ring,exp_add,exp_log tp]
    push_cast;rw [sq]
  rw [eq,←exp_add] at many
  have pos := mul_pos (show (0:ℝ)<m from Nat.cast_pos.mpr mp) (log_pos ht)
  linarith only [one_le_exp_iff.mp many,pos]

end Higher
end

/-! # The finite construction -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Directions Chance
variable {s d r : ℕ}
def target (s d r q : ℕ) := 16*r*bound s d r*q^2
def vertices (s d q : ℕ) := pop s d * (s^4)^2*q^3

lemma partition_line (F : Type) [Fintype F] (ps : 0 < s) (dj : number s d ≤ Fintype.card F) :
    ∃ n : ℕ, 0 < n ∧ number s d*n ≤ 2*Fintype.card F ∧ Nonempty (F ↪ Ix s d × Fin n) := by
  let q := Fintype.card F
  let J := number s d
  have jp : 0 < J := by unfold J number pop; positivity
  have a : J*(q/J) ≤ q := Nat.mul_div_le q J
  have b : q < J*(q/J) + J := by
    have k := Nat.div_add_mod q J
    have := Nat.mod_lt q jp
    omega
  refine ⟨q/J+1,Nat.succ_pos _,?_,Function.Embedding.nonempty_of_card_le ?_⟩
  · change J * (q / J+1) ≤ 2*q
    rw [mul_add,mul_one]
    change J ≤ q at dj
    omega
  · rw [Fintype.card_prod,cardIx,Fintype.card_fin,mul_add,mul_one]
    exact b.le

lemma exponent (m : ℕ) (pr : 0 < r) (ps : 0 < s)
    {t : ℕ} (h : 128*r*log t ≤ (pop s d:ℝ)/(s^4:ℕ)) :
    4*m*log t ≤ number s d * (m:ℝ) / (16*r*Fintype.card (Fiber s d)) := by
  have dp : 0 < pop s d := by unfold pop;positivity
  have k : 64*r*log t ≤ (pop s d:ℝ)/(s^4:ℕ) := by
    linarith only [h,show 0 ≤ (pop s d:ℝ)/(s^4:ℕ) by positivity]
  rw [cardFiber,le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at k
  have a := mul_le_mul_of_nonneg_right k
    (show 0 ≤ (pop s d:ℝ)*(s^4:ℕ)*m by positivity)
  unfold number
  push_cast at a ⊢
  linarith only [a]

theorem finite (F : Type) [Field F] [Fintype F] (r3 : 3 ≤ r)
    (ps : 0 < s) (A : Core s d r) (t : ℕ) (ht : 1 < (t:ℝ))
    (logsize : 128*r*log t ≤ (pop s d:ℝ)/(s^4:ℕ))
    (small : 2*(number s d * (8*r*bound s d r)+1) ≤ Fintype.card F)
    (num : vertices s d (Fintype.card F) ≤ t^2)
    (fit : target s d r (Fintype.card F) ≤ t) :
    ∃ H : LooseRamsey.Family (Vert F s d), (∀ e ∈ H, e.card = r) ∧ LooseRamsey.Free H ∧
      ∀ S : Finset (Vert F s d), S.card = t → ¬ LooseRamsey.Indept H S := by
  let : NeZero s := ⟨ps.ne'⟩
  let m := target s d r (Fintype.card F)
  have pr : 0 < r := by omega
  have pK := bound_pos (d:=d) r3 ps
  have nj : number s d ≤ Fintype.card F := by
    have h : number s d ≤ number s d * (8*r*bound s d r) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  obtain ⟨n,pn,cn,⟨e⟩⟩ := partition_line F ps nj
  let : NeZero n := ⟨pn.ne'⟩
  let sets := ((univ : Finset (Vert F s d)).powersetCard m).filter A.Clean
  let bad (S : Finset (Vert F s d)) (a : Line F → Draw F s d r n) :=
    ∀ l, ¬Hit e S l (a l)
  have count : sets.card ≤ (t^2)^m := by
    apply (card_filter_le _ _).trans
    rw [card_powersetCard,card_univ,cardV]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left num _)
  have miss (S) (h : S ∈ sets) : Pr (bad S) ≤ exp (-(4*m*log t)) := by
    obtain ⟨sz,clean⟩ := mem_filter.mp h
    have eq := (mem_powersetCard.mp sz).2
    apply (all_lines e r3 S (A.limit S clean) cn small eq).trans
    rw [eq]
    exact exp_le_exp.mpr (neg_le_neg (exponent m pr ps logsize))
  have mp : 0 < m := by unfold m target; positivity
  obtain ⟨a,hit⟩ := hit_all sets bad count ht mp miss
  refine ⟨finalGraph e A a,fun _ h => (mem_filter.mp h).2.1,finalFree e A a,?_⟩
  intro S size ind
  obtain ⟨T,sub,len⟩ := exists_subset_card_eq (fit.trans_eq size.symm)
  have it : LooseRamsey.Indept (finalGraph e A a) T := fun Z h hZ => ind Z h (hZ.trans sub)
  have member : T ∈ sets := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,len⟩,inner_clean e A a T it⟩
  exact hit T member (fun l good => not_ind e A r3 a T l good it)

end Higher
end
