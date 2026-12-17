module
public import LooseRamsey.DenseGirth
public import LooseRamsey.StarScale
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Girth
variable {V : Type} [Fintype V] [DecidableEq V] {k d n : ℕ}

open Real

/-- An unconditional instance of the graph transfer. The graph of the
required density is constructed internally over a prime field. -/
theorem lower (r l a : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, c * ((t:ℝ)/log t)^((a:ℝ)/(a-1:ℝ)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := by
  have p : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  have pa : 0 < (a:ℝ) := by linarith
  have h := Stars.transfer r3 l4 (g:=1/a) (by positivity) ((div_lt_one pa).mpr p)
    (by norm_num : (0:ℝ) < 1/16) (dense l a l4 ha)
  have e : 1/(1-1/(a:ℝ)) = (a:ℝ)/(a-1:ℝ) := by
    rw [show 1-1/(a:ℝ) = (a-1:ℝ)/a from by field_simp,div_div_eq_mul_div,one_mul]
  rwa [e] at h
end LooseRamsey.Girth
