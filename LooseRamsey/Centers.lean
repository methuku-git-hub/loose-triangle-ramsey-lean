module

public import LooseRamsey.Variance

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

open Directions
/- For a given line, assign an abscissa to every index in J by
a random affine function. A zero slope contributes no line edges.
Centers all use one common uniform coordinate in their fibers. -/
variable {F J B : Type} [Field F] [Fintype F] [Fintype J] [Fintype B]
abbrev Centers (F B : Type) := F × F × B
def cen (l : Line F) (e : J ↪ F) (c : Centers F B) (i : J) : Point F × B :=
  (site l (c.1 * e i + c.2.1),c.2.2)
lemma cinj (l : Line F) (e : J ↪ F) (c : Centers F B) (a : c.1 ≠ 0)
    {i j} (h : (cen l e c i).1 = (cen l e c j).1) : i=j := by
  have u : c.1 * e i + c.2.1 = c.1 * e j + c.2.1 := congrArg Prod.fst h
  exact e.injective (mul_left_cancel₀ a (add_right_cancel u))

def clear (l : Line F) (e : J ↪ F) (c : Centers F B) (X : Finset (Point F × B)) (i : J) :=
  c.1 ≠ 0 ∧ cen l e c i ∈ X ∧
    ∀ j, ∀ x ∈ X, (cen l e c j).1 = x.1 → j=i
def lucky (l : Line F) (e : J ↪ F) (X : Finset (Point F × B)) :=
  univ.filter fun c => ∃ i, clear l e c X i

theorem centers (l : Line F) (e : J ↪ F) (X : Finset (Point F × B))
    (on : ∀ x ∈ X, On l x.1) (small : 2*(Fintype.card J * X.card+1) ≤ Fintype.card F) :
    X.card * Fintype.card J * Fintype.card F ≤ 2*(lucky l e X).card := by
  let A := X ×ˢ (univ : Finset J)
  let bad (v : (Point F × B) × J) :=
    insert (0:F) (A.image fun w => (w.1.1.1 - v.1.1.1) / (e w.2 - e v.2))
  let ok (v : (Point F × B) × J) := univ \ bad v
  have nA : A.card = X.card*Fintype.card J := by simp [A]
  have size (v) : Fintype.card F ≤ 2*(ok v).card := by
    have u : (bad v).card ≤ X.card*Fintype.card J+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans nA.le) _)
    unfold ok
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    rw [mul_comm (Fintype.card J)] at small
    omega
  let T := A.sigma ok
  let pack (w : Σ _ : (Point F × B) × J, F) : Centers F B :=
    (w.2,w.1.1.1.1-w.2*e w.1.2,w.1.1.2)
  have valid (w) (hw : w ∈ T) :
      cen l e (pack w) w.1.2 = w.1.1 ∧ clear l e (pack w) X w.1.2 := by
    obtain ⟨h,g⟩ := mem_sigma.mp hw
    have m := (mem_product.mp h).1
    have b := (mem_sdiff.mp g).2
    have a : w.2 ≠ 0 := fun he => b (mem_insert.mpr (Or.inl he))
    have ce : cen l e (pack w) w.1.2 = w.1.1 := by
      refine Prod.ext ?_ rfl
      change site l (w.2 * e w.1.2 + (w.1.1.1.1-w.2*e w.1.2)) = _
      rw [add_comm,sub_add_cancel,site_of_on (on _ m)]
    refine ⟨ce,a,ce.symm ▸ m,?_⟩
    intro j x hx p
    by_contra ne
    have eq : w.2 * e j + (w.1.1.1.1-w.2*e w.1.2) = x.1.1 := congrArg Prod.fst p
    apply b
    apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨(x,j),mem_product.mpr ⟨hx,mem_univ _⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr (e.injective.ne ne))).mpr
    dsimp
    rw [←eq];ring
  have sub : T.card ≤ (lucky l e X).card := by
    apply card_le_card_of_injOn pack
    · exact fun w hw => mem_filter.mpr ⟨mem_univ _,_,(valid w hw).2⟩
    intro u hu v hv h
    obtain ⟨a,_,b,c⟩ := valid u hu
    obtain ⟨p,_,_,d⟩ := valid v hv
    change pack u = pack v at h
    rw [h] at a b
    have j := d _ _ b rfl
    rw [j,p] at a
    have o : u.1=v.1 := Prod.ext a.symm j
    have s : u.2=v.2 := congrArg Prod.fst h
    exact Sigma.ext o (heq_of_eq s)
  apply le_trans _ (Nat.mul_le_mul_left 2 sub)
  unfold T
  rw [card_sigma,mul_sum,←nA]
  exact (by simpa using sum_le_sum (s:=A) fun v _ => size v)
end Higher
