module

public import LooseRamsey.GridCount
public import LooseRamsey.Alteration

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # The parameters and the array lemma -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open LooseRamsey
variable {s d r : ℕ}

def limitSide (r d : ℕ) :=
  (2*r^r * (1+4*(r-1)^2*(2*d+4)))^2 + 16*r^2

lemma miss_array (r3 : 3 ≤ r) (sp : 0 < s) (large : limitSide r d < s)
    (S : Finset (W s d)) (sz : S.card = 2*(r-1)^2*pop s d) :
    (Fintype.card (W s d):ℝ)^(2*(r-1)^2*pop s d) *
      exp (-((inside (candidates s d r) S).card * ((s:ℝ)/(s^d:ℕ)^(r-1)))) ≤ 1/2 := by
  let M : ℝ := s^d
  let J : ℝ := 2*(r:ℝ)^r
  let m : ℕ := 2*(r-1)^2*pop s d
  let n : ℝ := Fintype.card (W s d)
  let q : ℝ := (inside (candidates s d r) S).card
  let u := (((r-1:ℕ):ℝ))^2
  let v : ℝ := 2*d+4
  have rp : 0 < r := by omega
  have mp : 0 < M := by unfold M; positivity
  have jp : 0 < J := by unfold J; positivity
  have sl : (1:ℝ) ≤ s := by exact_mod_cast sp
  have ml : 1 ≤ M^2 := one_le_pow₀ (one_le_pow₀ sl)
  have root : 1 ≤ √(s:ℝ) := one_le_sqrt.mpr sl
  have lim : J * (1+4*u*v) ≤ √(s:ℝ) := by
    apply le_sqrt_of_sq_le
    unfold J u v
    exact_mod_cast (Nat.le_add_right _ _).trans large.le
  have main : M^(r+1) ≤ J*q := by
    unfold M J q inside
    exact_mod_cast candidate_count S r3 sz.ge
  have div : M^2 ≤ J*q / M^(r-1) := by
    rw [le_div_iff₀ (by positivity),←pow_add,show 2+(r-1)=r+1 by omega]
    exact main
  have nn : n = (s:ℝ)^(2*d+4) := by
    unfold n; rw [cardW,pow_add,pow_mul'];unfold pop;push_cast;ring
  have np : 0 < n := by rw [nn]; positivity
  have bn : log n ≤ v * (2*√(s:ℝ)) := by
    rw [nn,log_pow]
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr (show (0:ℝ)<s by positivity))
    rw [log_sqrt (Nat.cast_nonneg _)] at h
    unfold v
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have me : (m:ℝ) = 2*u*M^2 := by unfold m u M pop; push_cast; rfl
  have eq : (m:ℝ)*log n + 1 ≤ q * ((s:ℝ)/M^(r-1)) := by
    apply le_of_mul_le_mul_left _ jp
    calc
      _ ≤ J * ((m:ℝ)*(v*(2*√(s:ℝ))) + M^2*√(s:ℝ)) := by
        have z := one_le_mul_of_one_le_of_one_le ml root
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left bn
          (Nat.cast_nonneg _)) z) jp.le
      _ = J * (1+4*u*v) * (M^2*√(s:ℝ)) := by rw [me];ring
      _ ≤ √(s:ℝ)*(M^2*√(s:ℝ)) :=
        mul_le_mul_of_nonneg_right lim (by positivity)
      _ = M^2*s := by rw [mul_left_comm,←sq,sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right div (Nat.cast_nonneg s)).trans_eq (by ring)
  change n^m * exp (-(q * ((s:ℝ)/((s^d:ℕ):ℝ)^(r-1)))) ≤ _
  rw [Nat.cast_pow,← exp_log np,← exp_nat_mul,← exp_add]
  exact (exp_le_exp.mpr (by change (m:ℝ)*log n + -(q*((s:ℝ)/M^(r-1))) ≤ -1; linarith)).trans
    (by have k := Fibers.exp_recip (by norm_num : (0:ℝ) ≤ 1); norm_num at k ⊢;exact k)

lemma few_array (r3 : 3 ≤ r) (sp : 0 < s) (dd : d = dim r) (large : limitSide r d < s) :
    ((triangles (candidates s d r)).card:ℝ) * ((s:ℝ)/(s^d:ℕ)^(r-1))^3 < (pop s d:ℝ)/2 := by
  let M := (s:ℝ)^d
  have mp : 0 < M := by unfold M; positivity
  have vl : 16*(r:ℝ)^2 < (s:ℝ)^9 := by
    have low : 16*r^2 < s := (Nat.le_add_left _ _).trans_lt large
    exact_mod_cast low.trans_le (Nat.le_self_pow (by decide : 9 ≠ 0) s)
  have a := Nat.cast_le (α:=ℝ) |>.mpr (triangle_count r s d)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity))
  unfold pop
  push_cast
  have u : r-1 = (r-2)+1 := by omega
  let h := (s:ℝ)^4
  have ex : h^3 * (h^(r-2))^3 * (s:ℝ)^3 * (s:ℝ)^9 = M := by
    unfold M h
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    congr 1
    unfold dim at dd;omega
  change M^2 * h * ((2*(M*h)^(r-1))^2 * ((r:ℝ)^2*(2*(M*h)^(r-2)))) *
    ((s:ℝ)/M^(r-1))^3 < M^2/2
  rw [u,pow_succ (M*h) (r-2),pow_succ M (r-2),mul_pow M h (r-2)]
  have cut : 16*(r:ℝ)^2 * (h^3*(h^(r-2))^3*(s:ℝ)^3) < M := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left vl (by unfold h;positivity)).trans_eq ex
  field_simp
  linarith only [cut]



lemma cast_triangle {V : Type} [DecidableEq V] {e f g : Finset V}
    (h : Loose (e : Set V) f g) : LooseRamsey.Loose e f g := by
  obtain ⟨⟨x,ex⟩,⟨y,fy⟩,⟨z,gz⟩,tr⟩ := h
  refine ⟨card_eq_one.mpr ⟨x,coe_injective (by simpa using ex)⟩,?_,
    card_eq_one.mpr ⟨y,coe_injective (by simpa using fy)⟩,coe_injective (by simpa [Set.inter_assoc] using tr)⟩
  rw [inter_comm]
  exact card_eq_one.mpr ⟨z,coe_injective (by simpa using gz)⟩

/-- Lemma 5.1 with d = 12r, probability s/M^(r-1) and the
stated bound on the size of an independent set in the array. -/
theorem internal (r3 : 3 ≤ r) (sp : 0 < s) (dd : d = dim r) (large : limitSide r d < s) :
    Nonempty (Core s d r) := by
  let B := candidates s d r
  have un (e) (he : e ∈ B) : e.card = r := (mem_filter.mp he).2.1
  have pos : 0 < r-1 := by omega
  have dp : d ≠ 0 := by unfold dim at dd;omega
  have p1 : (s:ℝ)/((s^d:ℕ):ℝ)^(r-1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.le_self_pow dp s).trans (Nat.le_self_pow pos.ne' _)
  obtain ⟨G,sub,fr,ind⟩ := alteration B un r3 (2*(r-1)^2*pop s d) (pop s d)
    (by unfold pop;positivity) _ (by positivity) p1 (miss_array r3 sp large)
    (few_array r3 sp dd large)
  refine ⟨⟨G,fun e he => un _ (sub he),?_,?_,?_⟩⟩
  · intro e he
    obtain ⟨_,i,z,eq,inj⟩ := (mem_filter.mp (sub he)).2
    exact ⟨i,fun v hv w hw ne => ⟨(eq v hv).trans (eq w hw).symm,fun h => ne (inj hv hw h)⟩⟩
  · exact fun e he f hf g hg h => fr e he f hf g hg (cast_triangle h)
  · intro S hs
    rw [show cost r * pop s d = 2*(r-1)^2*pop s d + pop s d by unfold cost;ring]
    exact ind S hs

end Higher
end
