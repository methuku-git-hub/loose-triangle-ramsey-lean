module
public import LooseRamsey.Cycles
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Stars
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
         [DecidableEq V] [DecidableEq X] [DecidableEq Y]
         {G : V → Finset V} {l r : ℕ}

/-- Blocks of a split incidence relation. A projected incidence determines
both copies. This also allows the graph on the right to have isolated vertices. -/
structure Layout (G : V → Finset V) (X Y : Type) where
  base : X → V
  label : Y → V
  block : Y → Finset X
  adj : ∀ i x, x ∈ block i → label i ∈ G (base x)
  unique : ∀ i j x z, x ∈ block i → z ∈ block j →
    base x = base z → label i = label j → x = z ∧ i = j

variable (P : Layout G X Y)

def Layout.star (r : ℕ) (f : Y → X) : Family X :=
  univ.filter fun e => e.card = r ∧ ∃ i, e ⊆ P.block i ∧ f i ∈ e

lemma two {S : Finset V} {v a b : V} (m : a ∈ G v) (n : b ∈ G v)
    (x : a ∈ S) (y : b ∈ S) (d : a ≠ b) : 1 < (G v ∩ S).card :=
  one_lt_card.mpr ⟨a,mem_inter.mpr ⟨m,x⟩,b,mem_inter.mpr ⟨n,y⟩,d⟩

/-- A nonconstant cycle of block indices would induce minimum degree two
on at most 2l vertices of the original graph. -/
theorem free (hl : 0 < l) (hg : GirthAbove G (2*l)) (f : Y → X) :
    ¬ NontrivialBerge (P.star r f) l := by
  classical
  rintro ⟨C,U,a,b,⟨sub,cc,cu,inc,cut⟩,nt⟩
  have ex : ∀ e ∈ C, ∃ i, e ⊆ P.block i ∧ f i ∈ e :=
    fun e he => (mem_filter.mp (sub he)).2.2
  have cn : C.Nonempty := card_pos.mp (cc.symm ▸ hl)
  obtain ⟨e₀,he₀⟩ := cn
  obtain ⟨i₀,_⟩ := ex _ he₀
  let _ : Nonempty Y := ⟨i₀⟩
  choose! idx ih using ex
  let B := C.image idx
  let J := U.filter fun x => idx (a x) ≠ idx (b x)
  let S := B.image P.label ∪ J.image P.base
  have on (x) (hx : x ∈ U) : x ∈ P.block (idx (a x)) ∧ x ∈ P.block (idx (b x)) := by
    obtain ⟨ha,hb,_,ma,mb⟩ := inc x hx
    exact ⟨(ih _ ha).1 ma,(ih _ hb).1 mb⟩
  have inB (e) (he : e ∈ C) : P.label (idx e) ∈ S :=
    mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ he))
  have size : S.card ≤ 2*l := by
    have h := (card_union_le (B.image P.label) (J.image P.base)).trans
      (Nat.add_le_add (card_image_le.trans (show B.card ≤ C.card from card_image_le))
        (card_image_le.trans (show J.card ≤ U.card from card_filter_le _ _)))
    rw [cc,cu,←two_mul] at h
    exact h
  obtain ⟨v,hv,small⟩ := hg.2.2 S ⟨_,inB _ he₀⟩ size
  apply small.not_gt
  rcases mem_union.mp hv with hu|hu
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨e,he,ei⟩ := mem_image.mp hi
    let T := C.filter fun h => idx h = i
    have tn : T.Nonempty := ⟨e,mem_filter.mpr ⟨he,ei⟩⟩
    have ne : T ≠ C := by
      intro eq
      obtain ⟨h,mem,avoid⟩ := nt (f i)
      have a : idx h = i := (mem_filter.mp (show h ∈ T by rw [eq];exact mem)).2
      exact avoid (a ▸ (ih _ mem).2)
    obtain ⟨x,hx,xx,yx⟩ := cut T (filter_subset _ _) tn ne
    obtain ⟨y,hy,yy,xy⟩ := cut (C \ T) sdiff_subset
      (sdiff_nonempty.mpr fun h => ne (Subset.antisymm (filter_subset _ _) h))
      (by
        intro h
        exact (mem_sdiff.mp (show e ∈ C \ T by rw [h];exact he)).2 (mem_filter.mpr ⟨he,ei⟩))
    have ax := (mem_filter.mp xx).2
    have bx : idx (b x) ≠ i := fun h => yx (mem_filter.mpr ⟨(inc x hx).2.1,h⟩)
    have ay : idx (a y) ≠ i := fun h => (mem_sdiff.mp yy).2
      (mem_filter.mpr ⟨(inc y hy).1,h⟩)
    have by' : idx (b y) = i := by
      by_contra h
      exact xy (mem_sdiff.mpr ⟨(inc y hy).2.1,fun m => h (mem_filter.mp m).2⟩)
    have mx : x ∈ P.block i := ax ▸ (on x hx).1
    have my : y ∈ P.block i := by' ▸ (on y hy).2
    have jx : x ∈ J := mem_filter.mpr ⟨hx,by rw [ax];exact Ne.symm bx⟩
    have jy : y ∈ J := mem_filter.mpr ⟨hy,by rw [by'];exact ay⟩
    apply two ((hg.2.1 _ _).mp (P.adj i x mx)) ((hg.2.1 _ _).mp (P.adj i y my))
      (mem_union_right _ (mem_image_of_mem _ jx)) (mem_union_right _ (mem_image_of_mem _ jy))
    intro eq
    exact ay (by rw [←(P.unique i i x y mx my eq rfl).1];exact ax)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,ne⟩ := mem_filter.mp hx
    obtain ⟨mx,my⟩ := on x hx
    exact two (P.adj _ _ mx) (P.adj _ _ my) (inB _ (inc x hx).1)
      (inB _ (inc x hx).2.1) (fun h => ne (P.unique _ _ x x mx my rfl h).2)

end LooseRamsey.Stars
