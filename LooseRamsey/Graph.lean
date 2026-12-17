module
public import LooseRamsey.Orbit
public import LooseRamsey.Pad
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Girth
variable {V : Type} [Fintype V] [DecidableEq V] {k d n : ℕ}

variable {F : Type} [Field F] {u : ℕ}
open LooseRamsey.Girth.Flag

def Live (v : Node F k u) : Prop := ∃ P : Flag F, P.L k u = v ∨ P.R k u = v

lemma regular (v : {w : Node F k u // Live w}) :
    ∃ g : F → {w : Node F k u // Live w}, Function.Injective g ∧ ∀ b, Inc v.val (g b).val := by
  obtain ⟨P,h|h⟩ := v.property
  · refine ⟨fun b => ⟨(P.up b).R k u,P.up b,.inr rfl⟩,?_,
      fun b => ⟨P.up b,.inl ⟨(P.Lus k u b).trans h,rfl⟩⟩⟩
    intro a b e
    have t := Req (k:=k) (u:=u) (P:=P.up a) (Q:=P.up b) (congrArg Subtype.val e)
    simpa using t
  · refine ⟨fun b => ⟨(P.dn b).L k u,P.dn b,.inl rfl⟩,?_,
      fun b => ⟨P.dn b,.inr ⟨rfl,(P.Rds k u b).trans h⟩⟩⟩
    intro a b e
    have t := Leq (k:=k) (u:=u) (P:=P.dn a) (Q:=P.dn b) (congrArg Subtype.val e)
    simpa using t

lemma graph (F : Type) [Field F] [Fintype F]
    (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1)
    (size : 2*Fintype.card F^(k+k+u-1) ≤ n) :
    ∃ G : Fin n → Finset (Fin n), GirthAbove G (2*(k+u)) ∧ n*Fintype.card F ≤ 2*∑ v, (G v).card := by
  let A := {w : Node F k u // Live w}
  let E := fun v w : A => Inc v.val w.val
  let : Nonempty A := ⟨⟨(unit F).L k u,unit F,.inl rfl⟩⟩
  have card : Fintype.card (Node F k u) = 2*Fintype.card F^(k+k+u-1) := by
    unfold Node Code
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [two_mul]
    congr 1 <;> rw [←pow_add,←pow_add,←pow_succ',show k+((u-1)+(k-1))+1 = k+k+u-1 by omega]
  refine pad E (fun _ => Inc.not_self) (fun _ _ h => Inc.flip h) ?_ regular
    ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (card.le.trans size))
  intro w d h e
  exact long hk ku uk (f := fun i => (w i).val)
    ⟨e.length,e.adj,fun i g => e.ne i (Subtype.ext g),fun i => congrArg Subtype.val (e.period i)⟩ h
end LooseRamsey.Girth
