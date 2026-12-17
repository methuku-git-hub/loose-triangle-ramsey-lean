module
public import LooseRamsey.Close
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

variable {G : Family V} {K t : ℕ}

/-- Keep inclusion-minimal shapes of size at least three. -/
def Minimal (H : Family V) (K : ℕ) (A : Finset V) : Prop :=
  3 ≤ A.card ∧ Shape H K A ∧
    ∀ X ⊆ A, 3 ≤ X.card → Shape H K X → A = X

lemma count (ra : Rank G r) (red : ∀ e ∈ G, Minimal H K e) (d : ℕ) (X : Finset V)
    (dep : r ≤ X.card + d) (xs : 2 ≤ X.card) (h : 3 ≤ X.card ∨ ¬ Shape H K X) :
    (through G X).card ≤ (K+1)^d := by
  induction d generalizing X with
  | zero =>
    rw [pow_zero,card_le_one]
    have eq (e : Finset V) (he : e ∈ through G X) : X = e :=
      eq_of_subset_of_card_le (mem_filter.mp he).2 ((ra e (mem_filter.mp he).1).2.trans (by omega))
    exact fun u hu v hv => (eq u hu).symm.trans (eq v hv)
  | succ d ih =>
    by_cases ex : Shape H K X
    · have eq (e : Finset V) (he : e ∈ through G X) : e = X :=
        (red e (mem_filter.mp he).1).2.2 X (mem_filter.mp he).2 (h.resolve_right (not_not.mpr ex)) ex
      exact (card_le_one.mpr (fun u hu v hv => (eq u hu).trans (eq v hv).symm)).trans
        (Nat.one_le_pow _ _ (by omega))
    unfold Shape at ex
    push Not at ex
    obtain ⟨a,ha,b,hb,ab,Y,ys,ds,hit⟩ := ex
    rw [pow_succ',Nat.add_mul,one_mul]
    refine le_trans (byCover (through G X) Y (fun y => through G (insert y X)) ((K+1)^d)
      ?_ ?_) ((Nat.mul_le_mul_right _ ys).trans (Nat.le_add_right _ _))
    · intro e he
      obtain ⟨hg,s⟩ := mem_filter.mp he
      have bad : ¬ Disjoint e Y := by
        intro d
        obtain ⟨f,hf,m,n,p⟩ := (red e hg).2.1 _ (s ha) _ (s hb) ab Y ys d
        exact hit _ hf m n p
      obtain ⟨y,hy,ey⟩ := not_disjoint_iff.mp bad
      exact ⟨y,ey,mem_filter.mpr ⟨hg,insert_subset_iff.mpr ⟨hy,s⟩⟩⟩
    · intro y hy
      have yy := card_insert_of_notMem (disjoint_left.mp ds.symm hy)
      exact ih (insert y X) (by omega) (by omega) (Or.inl (by omega))

structure Model (G J : Family V) (r l : ℕ) : Prop where
  rank : Rank G r
  sub : G ⊆ J
  size : ∀ e ∈ J, e.card ≤ r
  avoid : NoCycle J l
  deg : ∀ X : Finset V, 2 ≤ X.card → (3 ≤ X.card ∨ X ∉ J) →
    (through G X).card ≤ (l*r+1)^r
  tri : ∀ e ∈ G, ∀ X ⊆ e, 3 ≤ X.card → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → {x,y} ∈ J) → e = X

theorem reduce (hl : 3 ≤ l) (hr : 3 ≤ r) (ra : Rank H r) (fr : ¬ HasLoose H l)
    (bd : Bounded H t) : ∃ G J : Family V, Model G J r l ∧ Bounded G t := by
  let K := l*r
  let G : Family V := univ.filter fun X => X.card ≤ r ∧ Minimal H K X
  let J : Family V := univ.filter fun X => X.card ≤ r ∧ Shape H K X
  have red (e) (he : e ∈ G) := (mem_filter.mp he).2.2
  have rank : Rank G r := fun e h => ⟨(red _ h).1,(mem_filter.mp h).2.1⟩
  have sub : G ⊆ J := fun e he =>
    mem_filter.mpr ⟨mem_univ _,(rank _ he).2,(red _ he).2.1⟩
  have hs (e) (h : e ∈ J) := (mem_filter.mp h).2
  refine ⟨G,J,⟨rank,sub,fun e h => (hs e h).1,
    noCycle hl fr hs (fun e h => (ra _ h).2),?_,?_⟩,?_⟩
  · intro X xs p
    refine count rank red r X (by omega) xs ?_
    rcases p with h|h
    · exact .inl h
    by_cases big : 3 ≤ X.card
    · exact .inl big
    exact .inr fun q => h (mem_filter.mpr ⟨mem_univ _,by omega,q⟩)
  · intro e h X s k all
    apply (red _ h).2.2 _ s k
    intro x hx y hy ne Z cap d
    have ds : Disjoint ({x,y} : Finset V) Z :=
      Disjoint.mono_left (insert_subset hx (singleton_subset_iff.mpr hy)) d
    exact (hs _ (all x hx y hy ne)).2 _ (by simp) _ (by simp) ne Z cap ds
  intro I m
  apply bd
  intro e he se
  let F := e.powerset.filter fun X => 3 ≤ X.card ∧ Shape H K X
  obtain ⟨X,hX,opt⟩ := exists_min_image F card
    ⟨e,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,(ra _ he).1,shapeEdge he⟩⟩
  obtain ⟨u,k,v⟩ := mem_filter.mp hX
  have w := mem_powerset.mp u
  apply m X _ (w.trans se)
  refine mem_filter.mpr ⟨mem_univ _,(card_le_card w).trans (ra _ he).2,k,v,?_⟩
  intro A sa ka va
  exact (eq_of_subset_of_card_le sa (opt _ (mem_filter.mpr
    ⟨mem_powerset.mpr (sa.trans w),ka,va⟩))).symm
end LooseRamsey.Cyc
