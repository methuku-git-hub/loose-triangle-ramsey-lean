module
public import LooseRamsey.Route
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

lemma popular {A B : Type} [Fintype B] [DecidableEq B] (s : Finset A)
    (ne : s.Nonempty) (f : A → B) :
    ∃ W, W ⊆ s ∧ W.Nonempty ∧ s.card ≤ Fintype.card B * W.card ∧
      ∀ a ∈ W, ∀ b ∈ W, f a = f b := by
  classical
  let z := fun b => s.filter fun a => f a = b
  obtain ⟨b,_,opt⟩ := exists_max_image univ (fun b => (z b).card)
    ⟨f ne.choose,mem_univ _⟩
  have aux := byCover s univ z (z b).card
    (fun a h => ⟨f a,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩) opt
  rw [card_univ] at aux
  refine ⟨z b,filter_subset _ _,?_,aux,fun a ha c hc =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm⟩
  by_contra! h
  simp [h,ne.ne_empty] at aux

def Ban (J : Family V) (D : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∀ S, Route J x y n S → Disjoint S D → False

variable {I : Type} [Fintype I] {w : V → I → ℕ} {P : I → Fin 3}
    {D W : Finset V} {h : Finset I → ℕ} {x y z : V}

def ties (w : V → I → ℕ) (x y : V) := univ.filter fun i => w x i = w y i

def pattern (w : V → I → ℕ) (x y : V) : I → Fin 3 :=
  fun i => if w x i = w y i then 0 else if w x i < w y i then 1 else 2

lemma transPat (p : pattern w x y = P) (q : pattern w y z = P) : pattern w x z = P := by
  subst P
  funext i
  have t := congrFun q i
  unfold pattern at *
  split_ifs at * <;> omega

def len (h : Finset I → ℕ) (P : I → Fin 3) := h (univ.filter fun i => P i = 0)

lemma patternLen (h : Finset I → ℕ) (p : pattern w x y = P) :
    h (ties w x y) = len h P := by
  subst P
  apply congrArg h
  apply filter_congr
  intro i _
  simp only [pattern]
  split_ifs <;> omega

/-- Code the terminals by distinct natural numbers. -/
def idx (x : V) : ℕ := (Fintype.equivFin V x).val

lemma sameIdx (h : idx x = idx y) : x = y :=
  (Fintype.equivFin V).injective (Fin.ext h)

def EndPath (J : Family V) (U D : Finset V) (w : V → I → ℕ)
    (P : I → Fin 3) (y : V) (n : ℕ) (S : Finset V) :=
  Disjoint S D ∧ (∀ v ∈ S, v ∈ U → idx v ≤ idx y) ∧
    ((n = 0 ∧ S = ∅) ∨ ∃ x ∈ U, pattern w x y = P ∧ Route J x y n S)

lemma appendEnd (p : EndPath J U D w P x n S) (xu : x ∈ U)
    (edge : e ∈ J) (ex : x ∈ e) (ey : y ∈ e) (ne : x ≠ y)
    (ed : Disjoint e D) (extreme : ∀ v ∈ e, v ∈ U → idx x ≤ idx v ∧ idx v ≤ idx y)
    (eq : pattern w x y = P) (off : Disjoint e (S \ U)) :
    EndPath J U D w P y (n+1) (S ∪ e) := by
  refine ⟨disjoint_union_left.mpr ⟨p.1,ed⟩,?_,.inr ?_⟩
  · intro v hv h
    rcases mem_union.mp hv with m|m
    · exact (p.2.1 _ m h).trans (extreme x ex xu).2
    exact (extreme v m h).2
  rcases p.2.2 with ⟨rfl,rfl⟩|⟨z,zu,t,b⟩
  · rw [empty_union]
    exact ⟨x,xu,eq,.one edge ex ey ne⟩
  refine ⟨z,zu,transPat t eq,b.snoc edge ex ey ne ?_⟩
  intro v hv he
  have hu : v ∈ U := by
    by_contra h
    exact disjoint_left.mp off he (mem_sdiff.mpr ⟨hv,h⟩)
  exact sameIdx (le_antisymm (p.2.1 _ hv hu) (extreme v he hu).1)

lemma longest (sz : ∀ e ∈ J, e.card ≤ r)
    (h : Finset I → ℕ) (hr : ∀ A, 0 < h A ∧ h A ≤ l)
    (w : V → I → ℕ) (U D : Finset V) (x : V) (P : I → Fin 3) :
    ∃ (c : Fin (l+1)) (S : Finset V), EndPath J U D w P x c.val S ∧
      c.val < len h P ∧ S.card ≤ l*r ∧
      ∀ n T, EndPath J U D w P x n T → n < len h P → n ≤ c.val := by
  let A := (range (len h P)).filter fun i => ∃ S, EndPath J U D w P x i S
  have low : 0 < len h P := (hr _).1
  have high : len h P ≤ l := (hr _).2
  have ne : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr low,∅,by simp [EndPath]⟩⟩
  obtain ⟨m,S,p⟩ := mem_filter.mp (max'_mem A ne)
  have lt := mem_range.mp m
  refine ⟨⟨A.max' ne,by omega⟩,S,p,lt,?_,fun n T q h =>
    le_max' A n (mem_filter.mpr ⟨mem_range.mpr h,T,q⟩)⟩
  rcases p.2.2 with ⟨_,rfl⟩|⟨z,_,_,q⟩
  · simp
  exact (q.size sz).trans (Nat.mul_le_mul_right _ (by omega))

end LooseRamsey.Cyc
