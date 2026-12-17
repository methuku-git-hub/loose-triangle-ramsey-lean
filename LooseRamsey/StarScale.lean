module
public import LooseRamsey.StarCount

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey.Stars

variable {l r t N : ℕ} {g c u A : ℝ}

lemma largeD (hg : 0 < g) (hc : 0 < c) (hN : ⌈(2/c)^(1/g)⌉₊ ≤ N) :
    c*(N:ℝ)^g ≤ 2*⌊c*(N:ℝ)^g⌋₊ := by
  have aux := Real.rpow_le_rpow (show 0 ≤ (2/c)^(1/g) by positivity)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) hg.le
  rw [←Real.rpow_mul (by positivity : 0 ≤ 2/c),one_div_mul_cancel hg.ne',rpow_one] at aux
  have z := (div_le_iff₀ hc).mp aux
  linarith only [z,Nat.lt_floor_add_one (c*(N:ℝ)^g)]

lemma budget (pg : 0 < g) (ng : g < 1) (pc : 0 < c) (ue : u = 1/(1-g))
    (a : A = 1 + 8*r*(8*u+1)/c) (n2 : 2 ≤ N) (lt : 1 ≤ log t)
    (low : ⌈(2/c)^(1/g)⌉₊ ≤ N)
    (high : (N:ℝ) ≤ ((t:ℝ)/(A*log t))^u) :
    4*r*N*⌈8*log N⌉₊ ≤ ⌊c*(N:ℝ)^g⌋₊*t := by
  have nu : 0 < 1-g := sub_pos.mpr ng
  have pu : 0 < u := by rw [ue];positivity
  have pa : 1 ≤ A := by rw [a]; exact le_add_of_nonneg_right (by positivity)
  have nap : 0 < A := by linarith
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nl : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have pt : (0:ℝ) < t := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg t)
    rw [h0,log_zero] at lt
    norm_num at lt
  have lp : 0 < log t := by linarith
  have hq : (t:ℝ)/(A*log t) ≤ t :=
    div_le_self pt.le (one_le_mul_of_one_le_of_one_le pa lt)
  have logb : log N ≤ u*log t := by
    have h := Real.log_le_log pn (high.trans (Real.rpow_le_rpow (by positivity) hq pu.le))
    rwa [Real.log_rpow pt] at h
  have mb : (⌈8*log N⌉₊:ℝ) ≤ (8*u+1)*log t := by
    linarith only [lt,logb,Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
      (Real.log_nonneg nl))]
  have nx := Real.rpow_le_rpow pn.le high nu.le
  rw [←Real.rpow_mul (by positivity : 0 ≤ (t:ℝ)/(A*log t)),ue,one_div_mul_cancel nu.ne',
    rpow_one, Real.rpow_sub pn,rpow_one] at nx
  have pp := Real.rpow_pos_of_pos pn g
  have bal := (div_le_div_iff₀ pp (by positivity : 0 < A*log t)).mp nx
  have ca : 8*r*(8*u+1) ≤ c*A := by
    rw [a,mul_add c 1,mul_one,mul_div_cancel₀ _ pc.ne']
    linarith
  have endp : 4*(r:ℝ)*N*(⌈8*log N⌉₊:ℝ) ≤ (⌊c*(N:ℝ)^g⌋₊:ℝ)*t := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    calc
      _ ≤ 2*(4*(r:ℝ)*N*((8*u+1)*log t)) := by gcongr
      _ = (8*r*(8*u+1))*((N:ℝ)*log t) := by ring
      _ ≤ c*A*((N:ℝ)*log t) := mul_le_mul_of_nonneg_right ca (by positivity)
      _ = c*((N:ℝ)*(A*log t)) := by ring
      _ ≤ c*((t:ℝ)*(N:ℝ)^g) := mul_le_mul_of_nonneg_left bal pc.le
      _ = (c*(N:ℝ)^g)*t := by ring
      _ ≤ (2*⌊c*(N:ℝ)^g⌋₊)*t := mul_le_mul_of_nonneg_right (largeD pg pc low) pt.le
      _ = _ := by ring
  exact_mod_cast endp

/-- Transfer a graph density hypothesis to an example at every large t. -/
theorem transfer (r3 : 3 ≤ r) (l4 : 4 ≤ l) (g0 : 0 < g) (g1 : g < 1)
    (hc : 0 < c)
    (graphs : ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*c*(N:ℝ)^((1:ℝ)+g) ≤ ∑ v, ((G v).card:ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, a * ((t:ℝ)/log t)^((1:ℝ)/(1-g)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := by
  obtain ⟨n₀,ex⟩ := graphs
  let J := 2+n₀+⌈(2/c)^(1/g)⌉₊
  let u := (1:ℝ)/(1-g)
  have pu : 0 < u := one_div_pos.mpr (sub_pos.mpr g1)
  let A := 1+8*r*(8*u+1)/c
  have pa : 0 < A := by unfold A;positivity
  let a := 1/(2*A^u)
  refine ⟨a,by unfold a;positivity,J+1+⌈exp 1⌉₊,?_⟩
  intro t ht
  have pt : 0 < t := by omega
  have tp : 0 < (t:ℝ) := by exact_mod_cast pt
  have lt : 1 ≤ log t := by
    have e : exp 1 ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    simpa using Real.log_le_log (exp_pos _) e
  have pl : 0 < log t := by linarith
  let x := ((t:ℝ)/(A*log t))^u
  have xp : 0 ≤ x := by unfold x;positivity
  have eq : a * ((t:ℝ)/log t)^u = x/2 := by
    unfold a x
    rw [show (t:ℝ)/(A*log t) = (t/log t)/A by field_simp,Real.div_rpow (by positivity) pa.le]
    ring
  let N := ⌊x⌋₊
  have ub : x < (N:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases big : J ≤ N
  · have nj : n₀ ≤ N := by unfold J at big;omega
    have n2 : 2 ≤ N := by unfold J at big;omega
    have low : ⌈(2/c)^(1/g)⌉₊ ≤ N := by unfold J at big;omega
    obtain ⟨G,hG,sz⟩ := ex N nj
    have pn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have ed : 2*N*⌊c*(N:ℝ)^g⌋₊ ≤ ∑ v, (G v).card := by
      rw [Real.rpow_add (by linarith : 0 < (N:ℝ)),rpow_one] at sz
      have b := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ c*(N:ℝ)^g))
        (by positivity : (0:ℝ) ≤ 2*N)
      have k : 2*(N:ℝ)*⌊c*(N:ℝ)^g⌋₊ ≤ ∑ v, ((G v).card:ℝ) := by linarith
      exact_mod_cast k
    obtain ⟨H,hr,hb,hs⟩ := finite G hG (by omega : 0 < r) (by omega) n2 pt ed
      (Nat.le_ceil _) (budget g0 g1 hc (u:=u) rfl (A:=A) rfl n2 lt low (Nat.floor_le xp))
    exact ⟨N,eq.le.trans (by linarith),H,hr,hb,fun h => hb (loose_berge (by omega) h),hs⟩
  · have e : ¬ NontrivialBerge (∅ : Family (Fin J)) l := by
      rintro ⟨C,X,f,b,⟨s,h,_⟩,_⟩
      have := card_le_card s
      simp only [card_empty] at this
      omega
    have nn : (N:ℝ)+1 ≤ J := by exact_mod_cast (show N+1 ≤ J by omega)
    refine ⟨J,eq.le.trans (by linarith),∅,by simp,e,
      fun h => e (loose_berge (by omega) h),?_⟩
    intro S sz
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
end LooseRamsey.Stars
