module
public import LooseRamsey.StarGirth
public import Mathlib.Data.Finset.Sigma
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Stars
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  [DecidableEq V] [DecidableEq X] [DecidableEq Y] {d D N : ℕ}

structure Parts (S : Finset V) (d : ℕ) (P : Family V) : Prop where
  size : ∀ e ∈ P, e.Nonempty ∧ e ⊆ S ∧ e.card ≤ d
  cover : ∀ x ∈ S, ∃ e ∈ P, x ∈ e
  disj : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, x ∈ f → e = f
  small : P.card*d ≤ S.card + d
  large : S.card ≤ (P.filter (fun e => e.card = d)).card*d + d

lemma parts (d : ℕ) (hd : 0 < d) (S : Finset V) : ∃ P, Parts S d P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : d ≤ S.card
    · obtain ⟨A,sub,sz⟩ := exists_subset_card_eq h
      have pos := card_pos.mp (hd.trans_eq sz.symm)
      have small := card_sdiff_of_subset sub
      obtain ⟨P,z⟩ := ih (S \ A) (ssubset_iff_of_subset sdiff_subset |>.mpr (by
        obtain ⟨x,hx⟩ := pos
        exact ⟨x,sub hx,fun n => (mem_sdiff.mp n).2 hx⟩))
      have cross (e) (he : e ∈ P) (x) (hx : x ∈ e) : x ∉ A :=
        (mem_sdiff.mp ((z.size _ he).2.1 hx)).2
      have np : A ∉ P := by
        obtain ⟨x,hx⟩ := pos
        exact fun he => cross A he x hx hx
      refine ⟨insert A P,?_,?_,?_,?_,?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl|he
        · exact ⟨pos,sub,sz.le⟩
        exact ⟨(z.size _ he).1,(z.size _ he).2.1.trans sdiff_subset,(z.size _ he).2.2⟩
      · intro x hx
        by_cases a : x ∈ A
        · exact ⟨A,mem_insert_self _ _,a⟩
        obtain ⟨e,m,hxe⟩ := z.cover x (mem_sdiff.mpr ⟨hx,a⟩)
        exact ⟨e,mem_insert_of_mem m,hxe⟩
      · intro e he f hf x hx hy
        rcases mem_insert.mp he with rfl|hm <;> rcases mem_insert.mp hf with rfl|hn
        · rfl
        · exact (cross _ hn _ hy hx).elim
        · exact (cross _ hm _ hx hy).elim
        · exact z.disj _ hm _ hn _ hx hy
      · rw [card_insert_of_notMem np, Nat.succ_mul]
        have := z.small
        omega
      · rw [filter_insert,ite_eq_left sz,card_insert_of_notMem (fun m => np (mem_filter.mp m).1),
          Nat.succ_mul]
        have := z.large
        omega
    · by_cases e : S.Nonempty
      · refine ⟨{S},?_,fun x hx => ⟨S,mem_singleton_self _,hx⟩,?_,?_,?_⟩
        · simpa using And.intro e (show S.card ≤ d by omega)
        · simp
        · simp
        · omega
      · rw [not_nonempty_iff_eq_empty.mp e]
        exact ⟨∅,by simp,by simp,by simp,by simp,by simp⟩

lemma degree_sum (L : X → Finset Y) (S : Finset X) :
    ∑ y : Y, (S.filter fun x => y ∈ L x).card = ∑ x ∈ S, (L x).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Split vertices into disjoint groups of d incident edges. Retain exactly
N left vertices even when most of the original vertices have small degree. -/
lemma left (G : V → Finset V) (hn : Fintype.card V = N) (pd : 0 < d)
    (edges : 2*N*d ≤ ∑ v, (G v).card) :
    ∃ (base : Fin N → V) (L : Fin N → Finset V),
      (∀ x, L x ⊆ G (base x)) ∧ (∀ x, (L x).card = d) ∧
      ∀ x z y, y ∈ L x → y ∈ L z → base x = base z → x = z := by
  choose P hp using fun v => parts d pd (G v)
  let F := fun v => (P v).filter (fun e => e.card = d)
  let A := univ.sigma F
  have big : N ≤ A.card := by
    have aux : ∑ v, (G v).card ≤ ∑ v, ((F v).card*d + d) :=
      sum_le_sum fun v _ => (hp v).large
    have h := edges.trans aux
    rw [sum_add_distrib,←sum_mul,sum_const,card_univ,hn,smul_eq_mul] at h
    unfold A
    rw [card_sigma]
    apply le_of_mul_le_mul_right _ pd
    linarith
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq big
  let f := (Fintype.equivFinOfCardEq (show Fintype.card Z = N by simpa using hc)).symm
  let a : Fin N → (Σ _ : V, Finset V) := fun x => (f x).val
  have inj : Function.Injective a := fun x y he => f.injective (Subtype.ext he)
  have good (x) : (a x).2 ∈ P (a x).1 ∧ (a x).2.card = d :=
    mem_filter.mp (mem_sigma.mp (hZ (f x).property)).2
  refine ⟨fun x => (a x).1, fun x => (a x).2,fun x =>
    ((hp _).size _ (good x).1).2.1,fun x => (good x).2,?_⟩
  intro x z y hx hz eq
  have m : (a z).2 ∈ P (a x).1 := by rw [show (a x).1 = (a z).1 from eq];exact (good z).1
  exact inj (Sigma.ext eq (heq_of_eq ((hp _).disj _ (good x).1 _ m _ hx hz)))

end LooseRamsey.Stars

namespace LooseRamsey.Stars
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X] {d D N : ℕ}

lemma Parts.count {A S : Finset X} {P : Family X} (h : Parts A D P) :
    ∑ e ∈ P, (S ∩ e).card = (S ∩ A).card := by
  have dis : Set.PairwiseDisjoint (↑P : Set (Finset X)) (fun e => S ∩ e) := by
    intro e he f hf ne
    exact disjoint_left.mpr fun x hx hy => ne (h.disj _ he _ hf _ (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  rw [←card_biUnion dis]
  congr 1
  ext x
  constructor
  · intro m
    obtain ⟨e,he,mm⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨(mem_inter.mp mm).1,(h.size _ he).2.1 (mem_inter.mp mm).2⟩
  · intro m
    obtain ⟨ms,ma⟩ := mem_inter.mp m
    obtain ⟨e,he,hx⟩ := h.cover _ ma
    exact mem_biUnion.mpr ⟨e,he,mem_inter.mpr ⟨ms,hx⟩⟩

theorem split (G : V → Finset V) (hn : Fintype.card V = N) (pd : 0 < d)
    (edges : 2*N*d ≤ ∑ v, (G v).card) (pD : 0 < D) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (P : Layout G (Fin N) Y),
      (∀ i, (P.block i).Nonempty ∧ (P.block i).card ≤ D) ∧
      Fintype.card Y * D ≤ N*d + N*D ∧
      ∀ S, ∑ i, (S ∩ P.block i).card = S.card*d := by
  obtain ⟨base,L,sub,sz,inj⟩ := left G hn pd edges
  let R := fun y => univ.filter fun x => y ∈ L x
  choose P hp using fun y => parts D pD (R y)
  let A := univ.sigma P
  let label : A → V := fun i => i.val.1
  let block : A → Finset (Fin N) := fun i => i.val.2
  have good (i : A) : block i ∈ P (label i) := (mem_sigma.mp i.property).2
  have inc (i : A) (x : Fin N) (m : x ∈ block i) : label i ∈ L x :=
    (mem_filter.mp (((hp _).size _ (good i)).2.1 m)).2
  have u : ∀ i j x z, x ∈ block i → z ∈ block j →
      base x = base z → label i = label j → x=z ∧ i=j := by
    intro i j x z hx hz eq le
    have xz := inj x z (label i) (inc i x hx) (le.symm ▸ inc j z hz) eq
    subst z
    refine ⟨rfl,Subtype.ext (Sigma.ext le (heq_of_eq ?_))⟩
    exact (hp (label i)).disj _ (good i) _ (le.symm ▸ good j) _ hx hz
  let B : Layout G (Fin N) A := ⟨base,label,block,fun i x hx => sub x (inc i x hx),u⟩
  refine ⟨A,inferInstance,inferInstance,B,?_,?_,?_⟩
  · intro i
    exact ⟨((hp _).size _ (good i)).1,((hp _).size _ (good i)).2.2⟩
  · rw [Fintype.card_coe,show A.card = ∑ v, (P v).card from card_sigma _ _, sum_mul]
    apply (sum_le_sum fun i _ => (hp i).small).trans
    unfold R
    rw [sum_add_distrib,degree_sum,sum_const,card_univ,hn,smul_eq_mul]
    simp [sz]
  · intro S
    change ∑ i : A, (S ∩ block i).card = S.card*d
    rw [show (∑ i : A, (S ∩ block i).card) = ∑ i ∈ A, (S ∩ i.2).card from
      sum_attach A (fun i => (S ∩ i.2).card)]
    unfold A
    rw [sum_sigma]
    calc
      _ = ∑ y, (S.filter fun x => y ∈ L x).card := by
        apply sum_congr rfl
        intro y _
        change ∑ e ∈ P y, (S ∩ e).card = _
        rw [(hp y).count]
        congr 1
        ext
        simp [R]
      _ = _ := by rw [degree_sum];simp [sz]

end LooseRamsey.Stars
