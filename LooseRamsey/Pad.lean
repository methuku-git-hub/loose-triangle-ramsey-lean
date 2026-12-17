module
public import LooseRamsey.Walk
public import Mathlib.Data.Fintype.Prod
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Girth
variable {V : Type} [Fintype V] [DecidableEq V] {k d n : ℕ}

/-- Complete copies, with unused vertices isolated. -/
theorem pad {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (E : A → A → Prop)
    (loop : ∀ v, ¬ E v v) (sym : ∀ v w, E v w → E w v)
    (no : ∀ f d, d ≤ k → Round E f d → False)
    (deg : ∀ a, ∃ g : B → A, Function.Injective g ∧ ∀ b, E a (g b))
    (room : Fintype.card A ≤ n) :
    ∃ G : Fin n → Finset (Fin n), GirthAbove G k ∧ n*Fintype.card B ≤ 2*∑ v, (G v).card := by
  let m := Fintype.card A
  let t := n/m
  have mp : 0 < m := Fintype.card_pos
  have low : n ≤ 2*(t*m) := by
    have h : m ≤ t*m := Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le mp).mpr
      (show 1*m ≤ n by simpa [m] using room))
    have e := Nat.mod_add_div n m
    rw [mul_comm m] at e
    have := Nat.mod_lt n mp
    unfold t at *
    omega
  have ss : Fintype.card (Fin t × A) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_mul_le_self _ _
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le ss
  let G := fun v => univ.filter fun w => ∃ (i : Fin t) (x y : A), p (i,x) = v ∧
    p (i,y) = w ∧ E x y
  have adj (v w) : w ∈ G v ↔ ∃ (i : Fin t) (x y : A), p (i,x) = v ∧ p (i,y) = w ∧ E x y :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have flip (v w) (h : w ∈ G v) : v ∈ G w := by
    obtain ⟨i,x,y,a,b,c⟩ := (adj _ _).mp h
    exact (adj _ _).mpr ⟨i,y,x,b,a,sym _ _ c⟩
  refine ⟨G,small _ ?_ (fun v w => ⟨flip _ _,flip _ _⟩) ?_,?_⟩
  · intro v h
    obtain ⟨i,x,y,a,b,c⟩ := (adj _ _).mp h
    have z := (Prod.mk.inj (p.injective (a.trans b.symm))).2
    exact loop _ (z ▸ c : E y y)
  · intro f d le h
    choose i x y src dst edge using (fun j => (adj _ _).mp (h.adj j))
    have step (j) := Prod.mk.inj (p.injective ((dst j).trans (src (j+1)).symm))
    refine no x d le ⟨h.length,fun j => (step j).2 ▸ edge j,?_,?_⟩
    · intro j eq
      apply h.ne j
      rw [←src j,←src (j+2),eq,(step j).1,(step (j+1)).1]
    · intro j
      exact (Prod.mk.inj (p.injective ((src (j+d)).trans ((h.period j).trans (src j).symm)))).2
  have bound (a : Fin t × A) : Fintype.card B ≤ (G (p a)).card := by
    obtain ⟨g,inj,h⟩ := deg a.2
    let e : B → ↥(G (p a)) := fun b =>
      ⟨p (a.1,g b),(adj _ _).mpr ⟨a.1,a.2,g b,rfl,rfl,h b⟩⟩
    have ie : Function.Injective e := fun _ _ eq =>
      inj (Prod.mk.inj (p.injective (congrArg Subtype.val eq))).2
    simpa using Fintype.card_le_of_injective e ie
  have cnt : t*m*Fintype.card B ≤ ∑ v, (G v).card := by
    calc
      _ = ∑ _ : Fin t × A, Fintype.card B := by simp [m]
      _ ≤ ∑ a : Fin t × A, (G (p a)).card := sum_le_sum fun a _ => bound a
      _ = ∑ v ∈ univ.image p, (G v).card := by rw [sum_image p.injective.injOn]
      _ ≤ ∑ v, (G v).card := sum_le_sum_of_subset (subset_univ _)
  apply (Nat.mul_le_mul_right _ low).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ cnt
end LooseRamsey.Girth
