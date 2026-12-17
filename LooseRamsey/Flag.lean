module
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Polynomial
noncomputable section
namespace LooseRamsey.Girth
variable {F : Type} [Field F] {k u l m : ℕ}

/- A flag is a determinant-one matrix with rows (a,b) and (Xc,d).
We keep k nonconstant coefficients of a and d, the first u coefficients
of b and the first k of c. Here k=floor(l/2) and u=ceil(l/2). -/

def Low (k : ℕ) (p q : F[X]) : Prop := X^k ∣ p - q

namespace Low
variable {a b c d : F[X]}
lemma coeff : Low k a b ↔ ∀ i < k, a.coeff i = b.coeff i := by
  simp [Low,X_pow_dvd_iff,coeff_sub,sub_eq_zero]

lemma trans (h : Low k a b) (g : Low k b c) : Low k a c :=
  coeff.mpr fun i hi => (coeff.mp h i hi).trans (coeff.mp g i hi)

lemma symm (h : Low k a b) : Low k b a := coeff.mpr fun i hi => (coeff.mp h i hi).symm

lemma weaken (h : Low k a b) (t : m ≤ k) : Low m a b :=
  coeff.mpr fun i hi => coeff.mp h i (lt_of_lt_of_le hi t)

lemma add (h : Low k a b) (g : Low k c d) : Low k (a+c) (b+d) := by
  unfold Low at *
  rw [add_sub_add_comm]
  exact dvd_add h g

lemma sub (h : Low k a b) (g : Low k c d) : Low k (a-c) (b-d) := by
  unfold Low at *
  rw [sub_sub_sub_comm]
  exact dvd_sub h g

lemma left (h : Low k a b) (p : F[X]) : Low k (p*a) (p*b) := by
  unfold Low at *
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right h _

lemma right (h : Low k a b) (p : F[X]) : Low k (a*p) (b*p) := by
  rw [mul_comm a,mul_comm b]
  exact h.left p

lemma shift (h : Low k a b) : Low (k+1) (X*a) (X*b) := by
  unfold Low at *
  rw [←mul_sub,pow_succ']
  exact mul_dvd_mul_left _ h

lemma mul (h : Low k a b) (g : Low k c d) : Low k (a*c) (b*d) :=
  (h.right c).trans (g.left b)
end Low

structure Flag (F : Type) [Field F] where
  a : F[X]
  b : F[X]
  c : F[X]
  d : F[X]
  a0 : a.coeff 0 = 1
  d0 : d.coeff 0 = 1
  det : a*d-X*(b*c) = 1

namespace Flag
variable (P Q : Flag F) (x y : F)

def unit (F : Type) [Field F] : Flag F := ⟨1,0,0,1,by simp,by simp,by simp⟩

def up : Flag F where
  a := P.a + C x * (X * P.c)
  b := P.b + C x * P.d
  c := P.c
  d := P.d
  a0 := by simp [P.a0]
  d0 := P.d0
  det := by convert P.det using 1;ring

def dn : Flag F where
  a := P.a
  b := P.b
  c := P.c + C x * P.a
  d := P.d + C x * (X * P.b)
  a0 := P.a0
  d0 := by simp [P.d0]
  det := by convert P.det using 1;ring

@[simp] lemma bu : (P.up x).b.coeff 0 = P.b.coeff 0 + x := by
  simp [up,P.d0]

@[simp] lemma cd : (P.dn x).c.coeff 0 = P.c.coeff 0 + x := by
  simp [dn,P.a0]

@[simp] lemma cu : (P.up x).c = P.c := rfl
@[simp] lemma bd : (P.dn x).b = P.b := rfl

@[ext] theorem ext {P Q : Flag F} (a : P.a = Q.a) (b : P.b = Q.b)
    (c : P.c = Q.c) (d : P.d = Q.d) : P = Q := by
  cases P; cases Q; congr

lemma up_add : (P.up x).up y = P.up (x+y) := by
  ext1 <;> simp only [up,map_add] <;> ring

lemma dn_add : (P.dn x).dn y = P.dn (x+y) := by
  ext1 <;> simp only [dn,map_add] <;> ring

@[simp] lemma up_zero : P.up 0 = P := by ext1 <;> simp [up]
@[simp] lemma dn_zero : P.dn 0 = P := by ext1 <;> simp [dn]

end Flag

structure Agree (k u : ℕ) (P Q : Flag F) : Prop where
  a : Low (k+1) P.a Q.a
  b : Low u P.b Q.b
  c : Low k P.c Q.c

namespace Agree
variable {P Q : Flag F}

lemma d (h : Agree k u P Q) (ku : k ≤ u) : Low (k+1) P.d Q.d := by
  have prime : IsCoprime (X : F[X]) P.a := by
    refine ⟨-(P.b*P.c),P.d,?_⟩
    convert P.det using 1
    ring
  apply prime.pow_left.dvd_of_dvd_mul_left
  rw [mul_sub]
  have z := ((h.b.weaken ku).mul h.c).shift
  have d₁ : Low (k+1) (P.a*P.d) (Q.a*Q.d) := by
    rw [show P.a*P.d = 1 + X*(P.b*P.c) from sub_eq_iff_eq_add.mp P.det,
      show Q.a*Q.d = 1 + X*(Q.b*Q.c) from sub_eq_iff_eq_add.mp Q.det]
    unfold Low
    rwa [add_sub_add_left_eq_sub]
  exact d₁.trans (h.a.symm.right Q.d)

lemma up (h : Agree k u P Q) (ku : k ≤ u) (uk : u ≤ k+1) (x : F) :
    Agree k u (P.up x) (Q.up x) :=
  ⟨h.a.add (h.c.shift.left _),h.b.add (((h.d ku).weaken uk).left _),h.c⟩

lemma dn (h : Agree k u P Q) (_ku : k ≤ u) (x : F) :
    Agree k u (P.dn x) (Q.dn x) :=
  ⟨h.a,h.b,h.c.add ((h.a.weaken (Nat.le_succ _)).left _)⟩
end Agree
end LooseRamsey.Girth
