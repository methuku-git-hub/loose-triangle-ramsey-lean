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

abbrev Code (F : Type) (k u : ℕ) :=
  F × (Fin k → F) × (Fin (u-1) → F) × (Fin (k-1) → F)
abbrev Node (F : Type) (k u : ℕ) := Code F k u ⊕ Code F k u

namespace Flag
variable (k u) (P Q : Flag F)

def key (x : F) : Code F k u :=
  (x,fun i => P.a.coeff (i.val+1),fun i => P.b.coeff (i.val+1),fun i => P.c.coeff (i.val+1))

def L : Node F k u := .inl ((P.up (-P.b.coeff 0)).key k u (P.c.coeff 0))
def R : Node F k u := .inr ((P.dn (-P.c.coeff 0)).key k u (P.b.coeff 0))

lemma LR : P.L k u ≠ Q.R k u := by simp [L,R]

@[simp] lemma Lus (x : F) : (P.up x).L k u = P.L k u := by
  simp [L,up_add]

@[simp] lemma Rds (x : F) : (P.dn x).R k u = P.R k u := by
  simp [R,dn_add]

variable {k u P Q}

lemma key_agree (h : P.key k u 0 = Q.key k u 0)
    (b : P.b.coeff 0 = Q.b.coeff 0) (c : P.c.coeff 0 = Q.c.coeff 0) :
    Agree k u P Q := by
  simp only [key,Prod.mk.injEq,true_and] at h
  constructor <;> apply Low.coeff.mpr <;> intro i hi <;> cases i with
  | zero => first | exact b | exact c | exact P.a0.trans Q.a0.symm
  | succ j =>
    first
    | exact congrFun h.1 ⟨j,by omega⟩
    | exact congrFun h.2.1 ⟨j,by omega⟩
    | exact congrFun h.2.2 ⟨j,by omega⟩

lemma Leq (h : P.L k u = Q.L k u) : P.c.coeff 0 = Q.c.coeff 0 :=
  congrArg Prod.fst (Sum.inl.inj h)
lemma Req (h : P.R k u = Q.R k u) : P.b.coeff 0 = Q.b.coeff 0 :=
  congrArg Prod.fst (Sum.inr.inj h)

lemma Lmove (ku : k ≤ u) (uk : u ≤ k+1) (h : P.L k u = Q.L k u) :
    Agree k u (P.up (Q.b.coeff 0 - P.b.coeff 0)) Q := by
  have z : Agree k u (P.up (-P.b.coeff 0)) (Q.up (-Q.b.coeff 0)) := by
    apply key_agree
    · exact congrArg (fun A : Code F k u => ((0:F),A.2)) (Sum.inl.inj h)
    · simp
    · simpa only [cu] using Leq h
  simpa [up_add,sub_eq_neg_add] using z.up ku uk (Q.b.coeff 0)

lemma Rmove (ku : k ≤ u) (h : P.R k u = Q.R k u) :
    Agree k u (P.dn (Q.c.coeff 0 - P.c.coeff 0)) Q := by
  have z : Agree k u (P.dn (-P.c.coeff 0)) (Q.dn (-Q.c.coeff 0)) := by
    apply key_agree
    · exact congrArg (fun A : Code F k u => ((0:F),A.2)) (Sum.inr.inj h)
    · simpa only [bd] using Req h
    · simp
  simpa [dn_add,sub_eq_neg_add] using z.dn ku (Q.c.coeff 0)

lemma same (ku : k ≤ u) (l : P.L k u = Q.L k u) (r : P.R k u = Q.R k u) :
    Agree k u P Q := by simpa [Leq l] using Rmove ku r

lemma keys (h : Agree k u P Q) (x : F) : P.key k u x = Q.key k u x := by
  simp only [key,Prod.mk.injEq,true_and]
  exact ⟨funext fun i => Low.coeff.mp h.a _ (by omega),
    funext fun i => Low.coeff.mp h.b _ (by omega),
    funext fun i => Low.coeff.mp h.c _ (by omega)⟩

lemma left (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1) (h : Agree k u P Q) :
    P.L k u = Q.L k u := by
  unfold L
  rw [Low.coeff.mp h.c 0 hk,Low.coeff.mp h.b 0 (by omega),keys (h.up ku uk _) _]

lemma right (hk : 0 < k) (ku : k ≤ u) (h : Agree k u P Q) :
    P.R k u = Q.R k u := by
  unfold R
  rw [Low.coeff.mp h.c 0 hk,Low.coeff.mp h.b 0 (by omega),keys (h.dn ku _) _]

lemma nextL (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1)
    (h : P.R k u = Q.R k u) (n : P.L k u ≠ Q.L k u) :
    ∃ x : F, x ≠ 0 ∧ (P.dn x).L k u = Q.L k u := by
  have eq := left hk ku uk (Rmove ku h)
  exact ⟨_,fun z => n (by simpa [z] using eq),eq⟩

lemma nextR (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1)
    (h : P.L k u = Q.L k u) (n : P.R k u ≠ Q.R k u) :
    ∃ x : F, x ≠ 0 ∧ (P.up x).R k u = Q.R k u := by
  have eq := right hk ku (Lmove ku uk h)
  exact ⟨_,fun z => n (by simpa [z] using eq),eq⟩
end Flag
end LooseRamsey.Girth
