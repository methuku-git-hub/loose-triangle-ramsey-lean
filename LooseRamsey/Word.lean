module
public import LooseRamsey.Flag
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Polynomial
noncomputable section
namespace LooseRamsey.Girth
variable {F : Type} [Field F] {k u l m : ℕ}

namespace Flag
variable (P Q : Flag F)

/-- The matrix Q times the inverse of P. -/
def rel : Flag F where
  a := Q.a * P.d - X*(Q.b*P.c)
  b := Q.b * P.a - Q.a * P.b
  c := Q.c * P.d - Q.d * P.c
  d := Q.d * P.a - X*(Q.c*P.b)
  a0 := by simp [Q.a0,P.d0]
  d0 := by simp [Q.d0,P.a0]
  det := by
    calc
      _ = (Q.a*Q.d-X*(Q.b*Q.c))*(P.a*P.d-X*(P.b*P.c)) := by ring
      _ = 1 := by rw [P.det,Q.det,mul_one]

@[simp] lemma rel_self : P.rel P = unit F := by
  ext1 <;> simp only [rel,unit]
  · exact P.det
  · ring
  · ring
  · rw [mul_comm P.d,mul_comm P.c];exact P.det

lemma rel_up (x : F) : P.rel (Q.up x) = (P.rel Q).up x := by
  ext1 <;> simp only [rel,up] <;> ring

lemma rel_dn (x : F) : P.rel (Q.dn x) = (P.rel Q).dn x := by
  ext1 <;> simp only [rel,dn] <;> ring

lemma return_rel (h : Agree k u P Q) (ku : k ≤ u) (uk : u ≤ k+1) :
    Agree k u (P.rel Q) (unit F) := by
  rw [← P.rel_self]
  exact ⟨(h.a.symm.right _).sub (((h.b.symm.weaken ku).right _).shift),
    (h.b.symm.right _).sub ((h.a.symm.weaken uk).right _),
    (h.c.symm.right _).sub (((h.d ku).symm.weaken (Nat.le_succ _)).right _)⟩

def tr : F[X] := P.a + P.d - C 2

/-- The trace minus two is minus the determinant of M-I. The orders
of vanishing therefore add. In odd lengths the extra coefficient is
needed in just one of the off-diagonal entries. -/
lemma vanish (h : Agree k u P (unit F)) (ku : k ≤ u) (uk : u ≤ k+1) :
    X^(k+u+1) ∣ P.tr := by
  have a : X^(k+1) ∣ P.a-1 := h.a
  have b : X^u ∣ P.b := by simpa [Low,unit] using h.b
  have c : X^k ∣ P.c := by simpa [Low,unit] using h.c
  have d : X^(k+1) ∣ P.d-1 := h.d ku
  have e : P.tr = X*(P.b*P.c) - (P.a-1)*(P.d-1) := by
    unfold tr
    rw [show X*(P.b*P.c) = P.a*P.d-1 from by rw [sub_eq_iff_eq_add.mp P.det];ring, map_ofNat]
    ring
  rw [e]
  apply dvd_sub
  · rw [pow_succ',Nat.add_comm k,pow_add]
    exact mul_dvd_mul_left _ (mul_dvd_mul b c)
  · apply dvd_trans (pow_dvd_pow (X : F[X]) (show k+u+1 ≤ k+1+(k+1) by omega))
    rw [pow_add]
    exact mul_dvd_mul a d

/-- After m nonzero pairs of moves the upper left entry has degree
m and all the remaining entries have lower degree. -/
structure Growth (P : Flag F) (m : ℕ) : Prop where
  a : P.a.natDegree = m
  b : P.b = 0 ∨ P.b.natDegree < m
  c : P.c = 0 ∨ P.c.natDegree < m
  d : P.d.natDegree ≤ m ∧ (m = 0 ∨ P.d.natDegree < m)

lemma start : Growth (unit F) 0 := by constructor <;> simp [unit]

variable {P}
lemma Growth.step (h : P.Growth m) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Growth ((P.dn x).up y) (m+1) := by
  have xx := isUnit_iff_ne_zero.mpr hx
  have yy := isUnit_iff_ne_zero.mpr hy
  have nc : (P.dn x).c ≠ 0 ∧ (P.dn x).c.natDegree = m := by
    change P.c + C x * P.a ≠ 0 ∧ (P.c + C x * P.a).natDegree = m
    have eq : (C x * P.a).natDegree = m := (natDegree_C_mul_of_isUnit xx _).trans h.a
    rcases h.c with c|c
    · rw [c,zero_add]
      exact ⟨mul_ne_zero (by simpa) (fun e => by have z := P.a0;simp [e] at z),eq⟩
    have e := (natDegree_add_eq_right_of_natDegree_lt (show P.c.natDegree <
      (C x * P.a).natDegree by omega)).trans eq
    exact ⟨fun z => by rw [z,natDegree_zero] at e;omega,e⟩
  have db : (P.dn x).d.natDegree ≤ m := by
    change (P.d+C x*(X*P.b)).natDegree ≤ m
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C_mul_of_isUnit xx]
    apply max_le
    · exact h.d.1
    rcases h.b with e|e
    · simp [e]
    exact (natDegree_mul_le).trans (by rw [natDegree_X];omega)
  constructor
  · change (P.a + C y*(X*(P.dn x).c)).natDegree = m+1
    have eq : (C y*(X*(P.dn x).c)).natDegree = m+1 := by
      rw [natDegree_C_mul_of_isUnit yy,natDegree_X_mul nc.1,nc.2]
    exact (natDegree_add_eq_right_of_natDegree_lt (by have := h.a;omega)).trans eq
  · right
    change (P.b+C y*(P.dn x).d).natDegree < m+1
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_C_mul_of_isUnit yy]
    rcases h.b with e|e
    · rw [e,natDegree_zero];omega
    omega
  · exact .inr (nc.2.trans_lt (Nat.lt_succ_self _))
  · exact ⟨Nat.le_succ_of_le db,.inr (Nat.lt_succ_of_le db)⟩

lemma Growth.noReturn (h : P.Growth m) (pos : 0 < m) (size : m ≤ k+u)
    (ku : k ≤ u) (uk : u ≤ k+1) (endpt : Agree k u P (unit F)) : False := by
  have e : P.tr.natDegree = m := by
    have a := h.a
    have d := h.d.2.resolve_left pos.ne'
    unfold tr
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt
      (by omega),a]
    rw [natDegree_C,natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have ne : P.tr ≠ 0 := fun z => by rw [z,natDegree_zero] at e;omega
  have t := natDegree_le_of_dvd (P.vanish endpt ku uk) ne
  rw [natDegree_X_pow] at t
  omega
end Flag
end LooseRamsey.Girth
