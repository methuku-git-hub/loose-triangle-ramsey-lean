module
public import LooseRamsey.Cycles
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
namespace Draw
variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def mean (f : X → ℝ) : ℝ := (∑ x, f x) * (Fintype.card X:ℝ)⁻¹

lemma avg_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have p : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma avg_sub (f g : X → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean,sum_sub_distrib,sub_mul]

lemma avg_sum (S : Finset Z) (f : X → Z → ℝ) :
    mean (fun x => ∑ z ∈ S, f x z) = ∑ z ∈ S, mean (fun x => f x z) := by
  unfold mean
  rw [sum_comm,sum_mul]

lemma avg_le [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : mean f ≤ c := by
  apply le_trans _ (avg_const (X:=X) c).le
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma exists_ge [Nonempty X] (f : X → ℝ) : ∃ x, mean f ≤ f x := by
  obtain ⟨x,hx,h⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,avg_le (fun i => h i (mem_univ _))⟩

def event (S : Finset X) (c : X → Y) (f : X → Y) := ∀ i ∈ S, f i = c i

theorem draw [Nonempty Y] (S : Finset X) (c : X → Y) (a : ℝ) :
    mean (fun f => if event S c f then a else 0) = a * ((Fintype.card Y:ℝ)⁻¹)^S.card := by
  have h : (univ.filter (event S c)) = Fintype.piFinset
      (fun x => if x ∈ S then {c x} else (univ : Finset Y)) := by
    ext f
    simp [event,Fintype.mem_piFinset]
    constructor
    · intro hf x
      split
      · rename_i hx;simpa using hf x hx
      · exact mem_univ _
    · intro h x hx
      simpa [hx] using h x
  have cp : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have mass : (↑(univ.filter (event S c)).card:ℝ) =
      (Fintype.card (X → Y):ℝ) * ((Fintype.card Y:ℝ)⁻¹)^S.card := by
    rw [h,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_fun,Nat.cast_pow]
    have pp : ∀ x : X, ((if x ∈ S then {c x} else (univ : Finset Y)).card:ℝ)
        = Fintype.card Y * (if x ∈ S then (Fintype.card Y:ℝ)⁻¹ else 1) := by
      intro x
      split <;> simp [cp.ne']
    simp_rw [pp]
    rw [prod_mul_distrib,prod_const,card_univ,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  have pos : (0:ℝ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [←sum_filter,sum_const,nsmul_eq_mul,mass]
  field_simp

theorem thin [Nonempty Y] (T : Finset Z) (S : Z → Finset X) (c : Z → X → Y)
    (k : ℕ) (len : ∀ z ∈ T, (S z).card ≤ k) :
    ∃ f : X → Y, T.card ≤ (T.filter fun z => event (S z) (c z) f).card * Fintype.card Y ^ k := by
  let pick := fun (f : X → Y) z => if event (S z) (c z) f then (1:ℝ) else 0
  obtain ⟨f,hf⟩ := exists_ge (fun f => ∑ z ∈ T, pick f z)
  refine ⟨f,?_⟩
  have cp : (1:ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α:=Y)
  have cp0 : (0:ℝ) < Fintype.card Y := by linarith
  rw [avg_sum] at hf
  have m : (T.card:ℝ) * ((Fintype.card Y:ℝ)^k)⁻¹ ≤
      (T.filter fun z => event (S z) (c z) f).card := by
    calc
      _ = ∑ _ ∈ T, ((Fintype.card Y:ℝ)^k)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, mean fun g => pick g z := by
        apply sum_le_sum
        intro z hz
        unfold pick
        rw [draw,one_mul,inv_pow]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ cp (len z hz))
      _ ≤ _ := hf.trans_eq (by unfold pick;rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one])
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)] at m
  exact_mod_cast m
end Draw
end LooseRamsey
