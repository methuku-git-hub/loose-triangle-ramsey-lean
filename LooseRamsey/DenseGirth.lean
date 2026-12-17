module
public import LooseRamsey.Graph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Bertrand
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

/-- Choose the field size within a factor of four of the desired root. -/
lemma prime {a : ℕ} (ha : 1 ≤ a) (hn : 4^a ≤ n) :
    ∃ q : ℕ, Nat.Prime q ∧ 2*q^a ≤ n ∧ (n:ℝ)^((1:ℝ)/a) ≤ 4*q := by
  let x := (n:ℝ)^((1:ℝ)/a)
  have pa : 0 < (a:ℝ) := by exact_mod_cast ha
  have root : x^a = n := by
    unfold x
    rw [←rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),one_div_mul_cancel pa.ne',rpow_one]
  have xp : 0 ≤ x := by unfold x;positivity
  have big : 4 ≤ x := by
    by_contra! h
    have p := pow_lt_pow_left₀ h xp (by omega : a ≠ 0)
    rw [root] at p
    exact (not_lt_of_ge (by exact_mod_cast hn)) p
  have flo : 0 < ⌊x/4⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul _ flo.ne'
  have upper : 2*(q:ℝ) ≤ x := by
    have h : (q:ℝ) ≤ 2*⌊x/4⌋₊ := by exact_mod_cast hi
    linarith [Nat.floor_le (show 0 ≤ x/4 by positivity)]
  have count : 2*q^a ≤ n := by
    have p := pow_le_pow_left₀ (by positivity) upper a
    rw [mul_pow,root] at p
    have tw : (2:ℝ) ≤ 2^a := by exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) 2
    exact_mod_cast (mul_le_mul_of_nonneg_right tw (by positivity : 0 ≤ (q:ℝ)^a)).trans p
  have low : (⌊x/4⌋₊:ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x/4⌋₊+1 ≤ q from lo)
  exact ⟨q,hq,count,by change x ≤ _;linarith [Nat.lt_floor_add_one (x/4)]⟩

theorem dense (l a : ℕ) (hl : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*(1/16:ℝ)*(N:ℝ)^((1:ℝ)+1/(a:ℝ)) ≤ ∑ v, ((G v).card:ℝ) := by
  refine ⟨4^a,?_⟩
  intro N hn
  obtain ⟨q,pr,fits,big⟩ := prime (by omega : 1 ≤ a) hn
  let : Fact q.Prime := ⟨pr⟩
  let k := l/2
  let u := l-k
  have count : k+k+u-1 = a := by unfold u k;omega
  have eq : k+u = l := by unfold u k;omega
  obtain ⟨G,hg,b⟩ := graph (ZMod q) (n:=N) (k:=k) (u:=u) (by unfold k;omega)
    (by unfold u k;omega) (by unfold u k;omega) (by rwa [count,ZMod.card])
  rw [ZMod.card] at b
  rw [eq] at hg
  refine ⟨G,hg,?_⟩
  have nr : (N:ℝ)*q ≤ 2*∑ v, ((G v).card:ℝ) := by exact_mod_cast b
  have pos : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  rw [Real.rpow_add pos,Real.rpow_one]
  linarith only [nr,mul_le_mul_of_nonneg_left big pos.le]
end LooseRamsey.Girth
