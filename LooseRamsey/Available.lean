module

public import LooseRamsey.Structure

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Available vertices, edge replacement and changes of weight
-/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L a : ℝ} {P : Family V} {U : Finset V}

/-- Permitted pairs. Outside P the original codegree is bounded by K. -/
structure Permitted (H P : Family V) (r K : ℕ) : Prop where
  r3 : 3 ≤ r
  kr : r ≤ K
  rank : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r
  pair : ∀ e ∈ P, e.card = 2
  free : Free (H ∪ P)
  code : ∀ e : Finset V, e.card = 2 → e ∉ P → (through H e).card ≤ K

lemma Rank.allowPairs (ra : Rank H r) : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r :=
  fun e he => ⟨(by decide : 2 ≤ 3).trans (ra e he).1, (ra e he).2⟩

/-- We retain only vertices of positive weight and edges supported on them.
A is the set of available vertices, I the selected vertices, C the retained
edges. The cover condition is the invariant needed for independence. -/
structure Legal (H P : Family V) (A I : Finset V) (C : Family V) : Prop where
  dis : Disjoint A I
  live : ∀ e ∈ C, e ⊆ A ∪ I
  low : ∀ e ∈ C, 2 ≤ (e ∩ A).card
  kind : ∀ e ∈ C, e ∈ H ∪ P
  cover : ∀ e ∈ H, e ⊆ A ∪ I → ∃ f ∈ C, f ⊆ e

def wt (w : V → ℝ) (A e : Finset V) := ∏ v ∈ e ∩ A, w v

def adj (A : Finset V) (C : Family V) (x : V) :=
  univ.filter (fun y => x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y})

lemma adjSpec {x y : V} : y ∈ adj A C x ↔ x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y} := by
  simp [adj]

lemma adjMem {x y : V} (h : y ∈ adj A C x) : x ∈ A ∧ y ∈ A := by
  obtain ⟨_,e,_,he⟩ := adjSpec.mp h
  exact ⟨(mem_inter.mp (show x ∈ e ∩ A by rw [he]; simp)).2,
    (mem_inter.mp (show y ∈ e ∩ A by rw [he]; simp)).2⟩

lemma Legal.ind (h : Legal H P A I C) : Indept H I := by
  intro e he sub
  obtain ⟨f,hf,sf⟩ := h.cover e he (sub.trans subset_union_right)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.low _ hf))
  exact disjoint_left.mp h.dis (mem_inter.mp hx).2 (sub (sf (mem_inter.mp hx).1))

def keep (C : Family V) (D : Finset V) := C.filter (fun e => Disjoint e D)

lemma sameSup {e D : Finset V} (d : Disjoint e D) : e ∩ (A \ D) = e ∩ A := by
  ext x
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp d h.1⟩⟩

lemma Legal.drop (h : Legal H P A I C) (D : Finset V) :
    Legal H P (A \ D) (I \ D) (keep C D) := by
  refine ⟨h.dis.mono sdiff_subset sdiff_subset,?_,?_,?_,?_⟩
  · intro e he x hx
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    have hn := disjoint_left.mp hd hx
    have := h.live _ hc hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [sameSup hd]
    exact h.low e hc
  · exact fun e he => h.kind _ (mem_filter.mp he).1
  · intro e he s
    obtain ⟨f,hf,sf⟩ := h.cover e he (s.trans (union_subset_union sdiff_subset sdiff_subset))
    refine ⟨f,mem_filter.mpr ⟨hf,disjoint_left.mpr ?_⟩,sf⟩
    intro x hx
    have := s (sf hx)
    simp only [mem_union,mem_sdiff] at this
    tauto

lemma Legal.discard (h : Legal H P A I C) {D : Finset V} (hd : D ⊆ A) :
    Legal H P (A \ D) I (keep C D) := by
  have g := h.drop D
  rwa [sdiff_eq_self_of_disjoint (h.dis.symm.mono_right hd)] at g

lemma Legal.remove (h : Legal H P A I C) {s : V} (hs : s ∈ I) :
    Legal H P A (I.erase s) (keep C {s}) := by
  have g := h.drop {s}
  rwa [sdiff_eq_self_of_disjoint (h.dis.mono_right (singleton_subset_iff.mpr hs)),sdiff_singleton_eq_erase] at g

lemma Legal.select (h : Legal H P A I C) {x : V} (hx : x ∈ A) :
    Legal H P ((A \ adj A C x).erase x) (insert x I) (keep C (adj A C x)) := by
  have n : x ∉ adj A C x := fun h => (adjSpec.mp h).1 rfl
  have g := h.discard (D := adj A C x) (fun _ hy => (adjMem hy).2)
  have eq : (A \ adj A C x).erase x ∪ insert x I = (A \ adj A C x) ∪ I := by
    ext y
    by_cases hxy : y = x
    · subst y; simp [hx,n]
    · simp [hxy]
  refine ⟨?_,fun e he => eq.symm ▸ g.live _ he,?_,g.kind,fun e he hsub => g.cover e he (eq ▸ hsub)⟩
  · exact disjoint_left.mpr (fun y hy hi => (mem_insert.mp hi).elim (mem_erase.mp hy).1
      (disjoint_left.mp g.dis (mem_erase.mp hy).2))
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [inter_erase, sameSup hd]
    by_cases xx : x ∈ e ∩ A
    · by_contra! hh
      have hh2 : ((e ∩ A).erase x).card = 1 := by
        have := h.low e hc
        rw [card_erase_of_mem xx] at hh ⊢
        omega
      obtain ⟨y,hy⟩ := card_eq_one.mp hh2
      have yy : y ∈ (e ∩ A).erase x := by rw [hy]; simp
      have hey : y ∈ e := (mem_inter.mp (mem_erase.mp yy).2).1
      apply disjoint_left.mp hd hey
      exact adjSpec.mpr ⟨(mem_erase.mp yy).1.symm,e,hc,by rw [← hy,insert_erase xx]⟩
    · rw [erase_eq_of_notMem xx]; exact h.low _ hc
def replaceP (C : Family V) (P : Finset V) := insert P (C.filter (fun e => ¬ P ⊆ e))

variable {pairs : Family V}
lemma Legal.replace (h : Legal H pairs A I C) {P : Finset V} (ha : P ⊆ A)
    (hp : P.card = 2) (he : P ∈ pairs) : Legal H pairs A I (replaceP C P) := by
  refine ⟨h.dis,?_,?_,?_,?_⟩
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact ha.trans subset_union_left
    · exact h.live e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · rw [inter_eq_left.mpr ha,hp]
    · exact h.low e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact mem_union_right _ he
    · exact h.kind e (mem_filter.mp hh).1
  · intro e hm sub
    obtain ⟨f,hf,s⟩ := h.cover e hm sub
    by_cases g : P ⊆ f
    · exact ⟨P,mem_insert_self _ _,g.trans s⟩
    · exact ⟨f,mem_insert_of_mem (mem_filter.mpr ⟨hf,g⟩),s⟩

def inc (C : Family V) (x : V) := C.filter (x ∈ ·)
def remWt (w : V → ℝ) (A : Finset V) (x : V) (e : Finset V) :=
  ∏ v ∈ (e ∩ A).erase x, w v
def rate (w : V → ℝ) (A : Finset V) (C : Family V) (x : V) :=
  ∑ e ∈ inc C x, remWt w A x e
def pen (w : V → ℝ) (A : Finset V) (C : Family V) := ∑ e ∈ C, wt w A e

lemma wt_nn (hw : 0 ≤ w) (A e : Finset V) : 0 ≤ wt w A e :=
  prod_nonneg (fun i _ => hw i)
lemma rem_nn (hw : 0 ≤ w) (A : Finset V) (x : V) (e : Finset V) :
    0 ≤ remWt w A x e := prod_nonneg (fun i _ => hw i)
lemma rate_nn (hw : 0 ≤ w) (A : Finset V) (C : Family V) (x : V) :
    0 ≤ rate w A C x := sum_nonneg fun _ _ => rem_nn hw _ _ _
lemma pen_nn (hw : 0 ≤ w) (A : Finset V) (C : Family V) :
    0 ≤ pen w A C := sum_nonneg fun _ _ => wt_nn hw _ _

lemma dec_wt {x : V} {e : Finset V} (hx : x ∈ A) (he : x ∈ e) :
    w x * remWt w A x e = wt w A e :=
  mul_prod_erase _ _ (mem_inter.mpr ⟨he,hx⟩)

lemma dec_rate {x : V} (hx : x ∈ A) :
    w x * rate w A C x = pen w A (inc C x) := by
  unfold rate pen
  rw [mul_sum]
  exact sum_congr rfl fun e he => dec_wt hx (mem_filter.mp he).2

lemma legalSize (h : Legal H P A I C) (g : Permitted H P r K)
    {e : Finset V} (he : e ∈ C) : e.card ≤ r := by
  rcases mem_union.mp (h.kind _ he) with f|f
  · exact (g.rank _ f).2
  · rw [g.pair _ f]; exact (by decide : 2 ≤ 3).trans g.r3

lemma lightCount (h : Legal H P A I C) (g : Permitted H P r K)
    {x y : V} (ne : x ≠ y) (lt : {x,y} ∉ P) : (inc (inc C x) y).card ≤ K := by
  apply le_trans _ (g.code _ (card_pair ne) lt)
  apply card_le_card
  intro e he
  obtain ⟨hf,hy⟩ := mem_filter.mp he
  obtain ⟨ec,hx⟩ := mem_filter.mp hf
  have sub : ({x,y} : Finset V) ⊆ e := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  refine mem_filter.mpr ⟨?_,sub⟩
  rcases mem_union.mp (h.kind _ ec) with f|f
  · exact f
  · have eq := eq_of_subset_of_card_le sub ((g.pair e f).trans (card_pair ne).symm).le
    exact (lt (eq.symm ▸ f)).elim

lemma incidence (D : Finset V) (C : Family V) (f : V → Finset V → ℝ) :
    ∑ x ∈ D, ∑ e ∈ inc C x, f x e = ∑ e ∈ C, ∑ x ∈ D ∩ e, f x e := by
  simp only [inc,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_ite_mem _ _ _

lemma countInc (D A : Finset V) (w : V → ℝ) (C : Family V) :
    ∑ x ∈ D, pen w A (inc C x) = ∑ e ∈ C, ((D ∩ e).card:ℝ) * wt w A e := by
  unfold pen
  rw [incidence D C (fun _ e => wt w A e)]
  simp only [sum_const,nsmul_eq_mul]

lemma keep_single (C : Family V) (s : V) : keep C {s} = C.filter (fun e => s ∉ e) := by
  simp [keep]

lemma split_rate (w : V → ℝ) (A : Finset V) (C : Family V) (x s : V) :
    rate w A (inc C s) x + rate w A (keep C {s}) x = rate w A C x := by
  unfold rate
  rw [keep_single]
  have eq (p : Finset V → Prop) [DecidablePred p] :
      inc (C.filter p) x = (inc C x).filter p := by ext; simp [inc,and_comm,and_left_comm]
  rw [show inc C s = C.filter (s ∈ ·) from rfl,eq,eq]
  exact sum_filter_add_sum_filter_not _ (s ∈ ·) _

lemma split_pen (w : V → ℝ) (A : Finset V) (C : Family V) (s : V) :
    pen w A (inc C s) + pen w A (keep C {s}) = pen w A C := by
  rw [keep_single]
  exact sum_filter_add_sum_filter_not _ (s ∈ ·) _

/-- For a set of changes meeting each edge at most once, the change in
the edge sum is exactly the sum of its coordinate changes. -/
lemma pen_diff {D : Finset V} {u : V → ℝ} (hd : D ⊆ A) (same : ∀ x ∉ D, u x = w x)
    (once : ∀ e ∈ C, (D ∩ e).card ≤ 1) :
    pen u A C - pen w A C = ∑ x ∈ D, (u x - w x) * rate w A C x := by
  unfold pen rate
  simp only [mul_sum]
  rw [incidence D C (fun x e => (u x - w x)*remWt w A x e),← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rcases (D ∩ e).eq_empty_or_nonempty with h|⟨x,hx⟩
  · have eq : wt u A e = wt w A e := by
      refine prod_congr rfl fun v hv => same v ?_
      intro vd
      have m := mem_inter.mpr ⟨vd,(mem_inter.mp hv).1⟩
      rw [h] at m
      exact notMem_empty _ m
    rw [h,sum_empty,eq,sub_self]
  · obtain ⟨xd,xe⟩ := mem_inter.mp hx
    have xa := hd xd
    have eq : remWt u A x e = remWt w A x e := by
      refine prod_congr rfl fun v hv => same v ?_
      obtain ⟨ne,ve⟩ := mem_erase.mp hv
      exact fun vd => ne (card_le_one.mp (once e he) _ (mem_inter.mpr ⟨vd,(mem_inter.mp ve).1⟩) _ hx)
    rw [sum_eq_single_of_mem x hx (fun y hy ne =>
      (ne (card_le_one.mp (once e he) y hy x hx)).elim),← dec_wt xa xe,← dec_wt (w:=w) xa xe,eq,sub_mul]

lemma change_sum {D : Finset V} {u : V → ℝ} (hd : D ⊆ A) (same : ∀ x ∉ D, u x = w x)
    (f : V → ℝ → ℝ) :
    (∑ x ∈ A, f x (u x)) - ∑ x ∈ A, f x (w x) = ∑ x ∈ D, (f x (u x) - f x (w x)) := by
  rw [← sum_sub_distrib]
  exact (sum_subset hd fun x _ hx => by rw [same _ hx,sub_self]).symm

end LooseRamsey
end
