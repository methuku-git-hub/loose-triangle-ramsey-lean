module

public import LooseRamsey.Arrangement

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # The array in a fiber and allowed internal edges -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher


/-- The two values of Bool index row and column. -/
abbrev U (s d : ℕ) := Fin d → Fin s
abbrev W (s d : ℕ) := Bool → U s d × Fin (s^2)
abbrev dim (r : ℕ) := 12*r
abbrev pop (s d : ℕ) := (s^d)^2
abbrev cost (r : ℕ) := 2*(r-1)^2+1
variable {s d r : ℕ}

lemma cardU : Fintype.card (U s d) = s^d := by simp [U]
lemma cardW : Fintype.card (W s d) = pop s d * s^4 := by
  simp only [W,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pop]
  ring

def row (i : Bool) (v : W s d) := (v i).1
def height (i : Bool) (v : W s d) := (v i).2

def Allowed (r : ℕ) (e : Finset (W s d)) : Prop :=
  e.card = r ∧ ∃ i z, (∀ v ∈ e, row i v = z) ∧ Set.InjOn (height i) (e : Set (W s d))

def candidates (s d r : ℕ) := univ.filter fun e : Finset (W s d) => Allowed r e

structure Core (s d r : ℕ) where
  H : Finset (Finset (W s d))
  size : ∀ e ∈ H, e.card = r
  sep : ∀ e ∈ H, ∃ i, ∀ v ∈ e, ∀ w ∈ e, v ≠ w →
    row i v = row i w ∧ height i v ≠ height i w
  free : ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ¬ Loose (e : Set (W s d)) f g
  ind : ∀ S : Finset (W s d), (∀ e ∈ H, ¬ e ⊆ S) → S.card < cost r * pop s d

/-- A row or column has at most M times s^4 vertices. -/
lemma row_size (i : Bool) (z : U s d) :
    (univ.filter fun v : W s d => row i v = z).card ≤ s^d*s^4 := by
  let f (v : W s d) := ((v (!i)).1,height i v,height (!i) v)
  have n : Fintype.card (U s d × Fin (s^2) × Fin (s^2)) = s^d*s^4 := by
    rw [Fintype.card_prod,Fintype.card_prod,cardU,Fintype.card_fin]
    ring
  rw [← n,← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro u hu v hv eq
  have g := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  simp only [f,Prod.mk.injEq] at eq
  funext j
  rcases (show j = i ∨ j = !i by cases j <;> cases i <;> simp) with rfl|rfl
  · exact Prod.ext g eq.2.1
  · exact Prod.ext eq.1 eq.2.2

/-- The two heights determine the vertex within a fixed cell. -/
lemma both (T : Bool → U s d → Finset (Fin (s^2))) (ht : ∀ i z, (T i z).card ≤ r-1) :
    (univ.filter fun v : W s d => ∀ i, height i v ∈ T i (row i v)).card ≤
      (r-1)^2*pop s d := by
  let cells := (univ : Finset (U s d × U s d))
  let f (v : W s d) := (row false v,row true v)
  let S := univ.filter fun v : W s d => ∀ i, height i v ∈ T i (row i v)
  have per (p : U s d × U s d) :
      (S.filter fun v => f v = p).card ≤ (r-1)^2 := by
    apply le_trans _ (show ((T false p.1) ×ˢ (T true p.2)).card ≤ (r-1)^2 by
      rw [card_product,sq (r-1)]; exact Nat.mul_le_mul (ht _ _) (ht _ _))
    apply card_le_card_of_injOn (fun v => (height false v,height true v))
    · intro v h
      obtain ⟨vs,hp⟩ := mem_filter.mp h
      rw [← hp]
      exact mem_product.mpr ⟨(mem_filter.mp vs).2 false,(mem_filter.mp vs).2 true⟩
    · intro v hv w hw eq
      have key := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      simp only [f,Prod.mk.injEq] at key eq
      funext i
      cases i
      · exact Prod.ext key.1 eq.1
      · exact Prod.ext key.2 eq.2
  apply (card_le_mul_card_image_of_maps_to (s:=S) (f:=f) (t:=cells)
    (fun _ _ => mem_univ _) _ (fun p _ => per p)).trans
  simp only [cells,card_univ,Fintype.card_prod,cardU,pop,sq]
  exact le_rfl

end Higher
end
