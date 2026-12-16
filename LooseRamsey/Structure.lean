module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Reduction to bounded codegrees and the two edge counts
-/

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

abbrev Family (V : Type) := Finset (Finset V)

def Loose (a b c : Finset V) : Prop :=
  (a ∩ b).card = 1 ∧ (a ∩ c).card = 1 ∧ (b ∩ c).card = 1 ∧ a ∩ b ∩ c = ∅

def Free (H : Family V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ¬ Loose a b c

def Indept (H : Family V) (I : Finset V) : Prop := ∀ e ∈ H, ¬ e ⊆ I
def Bounded (H : Family V) (t : ℕ) : Prop := ∀ I, Indept H I → I.card ≤ t
def Rank (H : Family V) (r : ℕ) : Prop := ∀ e ∈ H, 3 ≤ e.card ∧ e.card ≤ r
def Expand (H : Family V) (r : ℕ) (X : Finset V) : Prop :=
  ∀ Y : Finset V, Y.card ≤ 2*r → Disjoint X Y → ∃ e ∈ H, X ⊆ e ∧ Disjoint e Y

def through (H : Family V) (X : Finset V) := H.filter (X ⊆ ·)

variable {H : Family V} {a b c : Finset V}

lemma exEdge (h : a ∈ H) : Expand H r a := fun _ _ d => ⟨a,h,Subset.rfl,d⟩

lemma exAvoid (h : Expand H r a) (hb : b.card ≤ r) (hc : c.card ≤ r) :
    ∃ e ∈ H, a ⊆ e ∧ e ∩ b = a ∩ b ∧ e ∩ c = a ∩ c := by
  have small : ((b ∪ c) \ a).card ≤ 2*r :=
    (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (by omega))
  obtain ⟨e,he,s,d⟩ := h _ small (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))
  have aux (x : V) (hx : x ∈ e) (hy : x ∈ b ∨ x ∈ c) : x ∈ a := by
    by_contra hn
    exact disjoint_left.mp d hx (mem_sdiff.mpr ⟨mem_union.mpr hy,hn⟩)
  refine ⟨e,he,s,?_,?_⟩
  · ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨aux x h.1 (.inl h.2),h.2⟩,fun h => ⟨s h.1,h.2⟩⟩
  · ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨aux x h.1 (.inr h.2),h.2⟩,fun h => ⟨s h.1,h.2⟩⟩

lemma exSize (ra : Rank H r) (h : Expand H r a) : a.card ≤ r := by
  obtain ⟨e,he,s,_⟩ := h ∅ (by simp) (by simp)
  exact (card_le_card s).trans (ra _ he).2

lemma exFree (ra : Rank H r) (fr : Free H) (ha : Expand H r a) (hb : Expand H r b)
    (hc : Expand H r c) : ¬ Loose a b c := by
  obtain ⟨e,he,_,eb,ec⟩ := exAvoid ha (exSize ra hb) (exSize ra hc)
  obtain ⟨f,hf,_,fe,fc⟩ := exAvoid hb (ra _ he).2 (exSize ra hc)
  obtain ⟨g,hg,_,ge,gf⟩ := exAvoid hc (ra _ he).2 (ra _ hf).2
  have ef : e ∩ f = a ∩ b := by rw [inter_comm,fe,inter_comm,eb]
  have eg : e ∩ g = a ∩ c := by rw [inter_comm,ge,inter_comm,ec]
  have fg : f ∩ g = b ∩ c := by rw [inter_comm,gf,inter_comm,fc]
  have tr : e ∩ f ∩ g = a ∩ b ∩ c := by
    rw [show e ∩ f ∩ g = (e ∩ f) ∩ (e ∩ g) by ext; simp; tauto,ef,eg]
    ext; simp; tauto
  intro h
  apply fr e he f hf g hg
  unfold Loose
  rw [tr,ef,eg,fg]
  exact h

structure Sparse (H : Family V) (r K : ℕ) : Prop where
  r3 : 3 ≤ r
  k1 : 1 ≤ K
  rank : Rank H r
  free : Free H
  code : ∀ P : Finset V, P.card = 2 → ¬Expand H r P → (through H P).card ≤ K

lemma minimal {α : Type} (f : α → ℕ) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have hex : ∃ k, ∃ x, P x ∧ f x = k := h.elim
    (fun x hx => ⟨f x,x,hx,rfl⟩)
  obtain ⟨x,hx,he⟩ := Nat.find_spec hex
  exact ⟨x,hx,fun y hy => he.le.trans (Nat.find_min' hex ⟨y,hy,rfl⟩)⟩
end LooseRamsey
end

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

/-- Count through a cover. The indexing family is allowed to overlap. -/
lemma byCover {X Y : Type} [DecidableEq X] (S : Finset X) (T : Finset Y)
    (B : Y → Finset X) (k : ℕ) (cover : ∀ x ∈ S, ∃ y ∈ T, x ∈ B y)
    (size : ∀ y ∈ T, (B y).card ≤ k) : S.card ≤ T.card*k := by
  have h : S ⊆ T.biUnion B := fun x hx => mem_biUnion.mpr (cover x hx)
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T (fun y => (B y).card) k size).trans_eq (smul_eq_mul _ _)))

def Reduced (H : Family V) (r : ℕ) := ∀ e ∈ H, ∀ X : Finset V,
    X ⊆ e → 3 ≤ X.card → Expand H r X → e = X

lemma reduce (ra : Rank H r) (fr : Free H) (bd : Bounded H t) :
    ∃ G : Family V, Rank G r ∧ Free G ∧ Bounded G t ∧ Reduced G r := by
  obtain ⟨G,⟨a,f,b⟩,opt⟩ := minimal (fun G : Family V => ∑ e ∈ G, e.card)
    (fun G => Rank G r ∧ Free G ∧ Bounded G t) ⟨H,ra,fr,bd⟩
  refine ⟨G,a,f,b,?_⟩
  intro e he X sub lo ex
  let J := insert X (G.erase e)
  have alt (z : Finset V) (hz : z ∈ J) : z = X ∨ z ∈ G :=
    (mem_insert.mp hz).imp_right (fun h => (mem_erase.mp h).2)
  have em (z : Finset V) (hz : z ∈ J) : Expand G r z :=
    (alt z hz).elim (fun h => h.symm ▸ ex) exEdge
  have m := opt J ⟨fun z hz => (alt z hz).elim (fun h => h.symm ▸
      (show 3 ≤ X.card ∧ X.card ≤ r from ⟨lo,exSize a ex⟩)) (a z),
    fun u hu v hv w hw => exFree a f (em u hu) (em v hv) (em w hw),by
      intro S hs
      apply b
      intro z hz sz
      by_cases h : z = e
      · exact hs X (mem_insert_self _ _) (sub.trans (h ▸ sz))
      exact hs z (mem_insert_of_mem (mem_erase.mpr ⟨h,hz⟩)) sz⟩
  apply (eq_of_subset_of_card_le sub ?_).symm
  change (∑ u ∈ G, u.card) ≤ ∑ u ∈ insert X (G.erase e), u.card at m
  have sum := sum_erase_add G (fun u => u.card) he
  by_cases hx : X ∈ G.erase e
  · rw [insert_eq_of_mem hx] at m
    omega
  rw [sum_insert hx] at m
  omega

lemma reduceCount (ra : Rank H r) (red : Reduced H r) (d : ℕ) (X : Finset V)
    (dep : r ≤ X.card + d) (xs : 2 ≤ X.card) (h : 3 ≤ X.card ∨ ¬ Expand H r X) :
    (through H X).card ≤ (2*r+1)^d := by
  induction d generalizing X with
  | zero =>
    rw [pow_zero,card_le_one]
    have eq (e : Finset V) (he : e ∈ through H X) : X = e :=
      eq_of_subset_of_card_le (mem_filter.mp he).2 ((ra e (mem_filter.mp he).1).2.trans (by omega))
    exact fun u hu v hv => (eq u hu).symm.trans (eq v hv)
  | succ d ih =>
    by_cases ex : Expand H r X
    · have eq (e : Finset V) (he : e ∈ through H X) : e = X :=
        red e (mem_filter.mp he).1 X (mem_filter.mp he).2 (h.resolve_right (not_not.mpr ex)) ex
      exact (card_le_one.mpr (fun u hu v hv => (eq u hu).trans (eq v hv).symm)).trans
        (Nat.one_le_pow _ _ (by omega))
    unfold Expand at ex
    push Not at ex
    obtain ⟨Y,ys,ds,hit⟩ := ex
    rw [pow_succ',Nat.add_mul,one_mul]
    refine le_trans (byCover (through H X) Y (fun y => through H (insert y X)) ((2*r+1)^d)
      ?_ ?_) ((Nat.mul_le_mul_right _ ys).trans (Nat.le_add_right _ _))
    · intro e he
      obtain ⟨hg,s⟩ := mem_filter.mp he
      obtain ⟨y,hy,ey⟩ := not_disjoint_iff.mp (hit e hg s)
      exact ⟨y,ey,mem_filter.mpr ⟨hg,insert_subset_iff.mpr ⟨hy,s⟩⟩⟩
    · intro y hy
      have yy := card_insert_of_notMem (disjoint_left.mp ds.symm hy)
      exact ih (insert y X) (by omega) (by omega) (Or.inl (by omega))

def boundK (r : ℕ) := (2*r+1)^r

theorem compressed (r3 : 3 ≤ r) (ra : Rank H r) (fr : Free H) (bd : Bounded H t) :
    ∃ G : Family V, Sparse G r (boundK r) ∧ Bounded G t := by
  obtain ⟨G,a,f,b,red⟩ := reduce ra fr bd
  exact ⟨G,⟨r3,Nat.one_le_pow _ _ (by omega),a,f,fun P hp ne =>
    reduceCount a red r P (by omega) (by omega) (.inr ne)⟩,b⟩
end LooseRamsey
end

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

lemma twoArms {x y v : V} {e : Finset V} (vx : v ∉ e) (hx : x ∈ e) (hy : y ∈ e)
    (ne : x ≠ y) : Loose {v,x} {v,y} e := by
  have xv : x ≠ v := fun eq => vx (eq ▸ hx)
  have yv : y ≠ v := fun eq => vx (eq ▸ hy)
  have aa : ({v,x} : Finset V) ∩ {v,y} = {v} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have bb : ({v,x} : Finset V) ∩ e = {x} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have cc : ({v,y} : Finset V) ∩ e = {y} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have dd : ({v} : Finset V) ∩ e = ∅ := by simp [vx]
  unfold Loose
  rw [aa,bb,cc,dd]
  simp

lemma spoke {x x' y y' v : V} {e : Finset V} (ve : v ∉ e)
    (hx : x ∈ e) (hx' : x' ∈ e) (ne : x ≠ x')
    (hy : y ∉ e) (hy' : y' ∉ e) (ny : y ≠ y') :
    Loose {v,x,y} {v,x',y'} e := by
  have aa : ({v,x,y} : Finset V) ∩ {v,x',y'} = {v} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have bb : ({v,x,y} : Finset V) ∩ e = {x} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have cc : ({v,x',y'} : Finset V) ∩ e = {x'} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have dd : ({v} : Finset V) ∩ e = ∅ := by simp [ve]
  unfold Loose
  rw [aa,bb,cc,dd]
  simp

lemma oneLight (sp : Sparse H r K) {x y z : V} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ¬ Expand H r {x,y} ∨ ¬ Expand H r {x,z} ∨ ¬ Expand H r {y,z} := by
  by_contra! bad
  exact exFree sp.rank sp.free bad.1 bad.2.1 bad.2.2
    (twoArms (by simp [a,b]) (by simp) (by simp) c)

lemma totalEdges (sp : Sparse H r K) :
    H.card ≤ Fintype.card V * (Fintype.card V * K) := by
  let B (x : V) (y : V) := if x ≠ y ∧ ¬Expand H r {x,y} then through H {x,y} else ∅
  have ok (x y : V) : (B x y).card ≤ K := by
    unfold B
    split
    next h => exact sp.code _ (card_pair h.1) h.2
    next => simp
  have cv (e : Finset V) (he : e ∈ H) : ∃ x ∈ univ, e ∈ univ.biUnion (B x) := by
    have mk (x y : V) (hx : x ∈ e) (hy : y ∈ e) (ne : x ≠ y) (l : ¬Expand H r {x,y}) :
        ∃ x ∈ univ, e ∈ univ.biUnion (B x) := by
      refine ⟨x,mem_univ _,mem_biUnion.mpr ⟨y,mem_univ _,?_⟩⟩
      simp [B,ne,l,through,he,insert_subset_iff,hx,hy]
    obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := two_lt_card.mp (sp.rank e he).1
    rcases oneLight sp a b c with d|d|d
    · exact mk x y hx hy a d
    · exact mk x z hx hz b d
    · exact mk y z hy hz c d
  rw [← card_univ]
  apply byCover H univ (fun x => univ.biUnion (B x)) _ cv
  intro x _
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun y _ => ok x y)).trans_eq
    (smul_eq_mul _ _))

def tips (H : Family V) (r : ℕ) (v : V) := univ.filter (fun x =>
  v ≠ x ∧ ¬Expand H r {v,x} ∧ ∃ y, {v,x,y} ∈ H ∧ Expand H r {v,y} ∧ Expand H r {x,y})

lemma tipInd (sp : Sparse H r K) (v : V) : Indept H (tips H r v) := by
  intro e he s
  obtain ⟨x,hx,z,hz,n⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) (sp.rank e he).1)
  obtain ⟨_,_,_,y,hy,vy,xy⟩ := mem_filter.mp (s hx)
  obtain ⟨_,_,_,u,hu,vu,zu⟩ := mem_filter.mp (s hz)
  have ve : v ∉ e := fun h => (mem_filter.mp (s h)).2.1 rfl
  have ye : y ∉ e := fun h => (mem_filter.mp (s h)).2.2.1 vy
  have ue : u ∉ e := fun h => (mem_filter.mp (s h)).2.2.1 vu
  by_cases ny : y = u
  · subst u
    rw [pair_comm x y] at xy
    rw [pair_comm z y] at zu
    exact exFree sp.rank sp.free xy zu (exEdge he) (twoArms ye hx hz n)
  exact sp.free _ hy _ hu _ he (spoke ve hx hz n ye ue ny)
end LooseRamsey
end

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

def spokePair (a : V × V) : Finset V := {a.1,a.2}
def rays (H : Family V) (r : ℕ) (v : V) := (univ : Finset (V × V)).filter (fun a =>
  v ≠ a.1 ∧ v ≠ a.2 ∧ a.1 ≠ a.2 ∧ {v,a.1,a.2} ∈ H ∧ ¬Expand H r {v,a.1} ∧ ¬Expand H r {v,a.2})
def separated (M : Finset (V × V)) :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (spokePair a) (spokePair b)

lemma maximalRays (R : Finset (V × V)) :
    ∃ M ⊆ R, separated M ∧ ∀ a ∈ R, ∃ d ∈ M, ¬Disjoint (spokePair a) (spokePair d) := by
  let good := R.powerset.filter separated
  have emp : ∅ ∈ good := by simp [good,separated]
  obtain ⟨M,hm,opt⟩ := exists_max_image good Finset.card ⟨∅,emp⟩
  obtain ⟨s,sep⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp s,sep,?_⟩
  intro a ha
  by_contra! no
  have an : a ∉ M := fun h => disjoint_left.mp (no a h)
    (show a.1 ∈ spokePair a by simp [spokePair]) (by simp [spokePair])
  have more : separated (insert a M) := by
    intro b hb d hd ne
    rcases mem_insert.mp hb with rfl|u
    · exact no d ((mem_insert.mp hd).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hd with rfl|v
    · exact (no b u).symm
    exact sep _ u _ v ne
  have q := opt (insert a M) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset_iff.mpr ⟨ha,mem_powerset.mp s⟩),more⟩)
  rw [card_insert_of_notMem an] at q
  omega

lemma raySize (v : V) (sp : Sparse H r K) (bd : Bounded H t)
    (M : Finset (V × V)) (s : M ⊆ rays H r v) (sep : separated M) : M.card ≤ t := by
  have a1 (a : V × V) : a.1 ∈ spokePair a := by simp [spokePair]
  have a2 (a : V × V) : a.2 ∈ spokePair a := by simp [spokePair]
  have each (a : V × V) (ha : a ∈ M) := (mem_filter.mp (s ha)).2
  have eq (a : V × V) (ha : a ∈ M) (b : V × V) (hb : b ∈ M) (e : a.1 = b.1) : a = b := by
    by_contra ne
    exact disjoint_left.mp (sep a ha b hb ne) (a1 a) (e.symm ▸ (a1 b))
  have sub : Set.InjOn Prod.fst (↑M : Set (V × V)) := fun _ ha _ hb ee => eq _ ha _ hb ee
  rw [← card_image_of_injOn sub]
  apply bd
  intro e he sube
  have outside (a : V × V) (ha : a ∈ M) : a.2 ∉ e := by
    intro h
    obtain ⟨b,hb,bb⟩ := mem_image.mp (sube h)
    by_cases ab : a = b
    · subst b; exact (each a ha).2.2.1 bb
    exact disjoint_left.mp (sep b hb a ha (Ne.symm ab)) (a1 b) (bb.symm ▸ a2 a)
  have ve : v ∉ e := by
    intro u
    obtain ⟨a,ha,eq⟩ := mem_image.mp (sube u)
    exact (each a ha).1 eq.symm
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) (sp.rank e he).1)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sube hx)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (sube hy)
  have nn : a.2 ≠ b.2 := fun h => disjoint_left.mp
    (sep a ha b hb (fun ab => ne (congrArg Prod.fst ab))) (a2 a) (h.symm ▸ a2 b)
  exact sp.free _ (each a ha).2.2.2.1 _ (each b hb).2.2.2.1 _ he
    (spoke ve hx hy ne (outside a ha) (outside b hb) nn)

lemma pivot (v : V) (sp : Sparse H r K) (bd : Bounded H t) :
    ∃ T : Finset V, T.card ≤ 3*t ∧ (∀ x ∈ T, v ≠ x ∧ ¬Expand H r {v,x}) ∧
      tips H r v ⊆ T ∧ ∀ a ∈ rays H r v, a.1 ∈ T ∨ a.2 ∈ T := by
  obtain ⟨M,s,d,cv⟩ := maximalRays (rays H r v)
  let W := M.biUnion spokePair
  have wc : W.card ≤ M.card * 2 := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_card_nsmul _ _ 2 ?_) (smul_eq_mul _ _).le
    intro a ha
    exact (card_pair (mem_filter.mp (s ha)).2.2.2.1).le
  let T := tips H r v ∪ W
  refine ⟨T,(card_union_le _ _).trans ?_,?_,subset_union_left,?_⟩
  · have := raySize v sp bd M s d
    have := bd _ (tipInd sp v)
    omega
  · intro x hx
    rcases mem_union.mp hx with t|u
    · exact ⟨(mem_filter.mp t).2.1,(mem_filter.mp t).2.2.1⟩
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp u
    obtain ⟨_,a1,a2,_,_,l1,l2⟩ := mem_filter.mp (s ha)
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨a1,l1⟩
    obtain rfl := mem_singleton.mp hx
    exact ⟨a2,l2⟩
  · intro a ha
    obtain ⟨b,hb,h⟩ := cv a ha
    obtain ⟨x,hx,xx⟩ := not_disjoint_iff.mp h
    have k : x ∈ T := mem_union_right _ (mem_biUnion.mpr ⟨b,hb,xx⟩)
    rcases mem_insert.mp hx with rfl|hh
    · exact .inl k
    · exact .inr ((mem_singleton.mp hh) ▸ k)
end LooseRamsey
end

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

lemma triples (sp : Sparse H r K) (bd : Bounded H t) :
    (H.filter (fun e => e.card = 3)).card ≤ Fintype.card V * (3*t*K) := by
  choose T sz light inc hits using (fun v => pivot v sp bd)
  let B := fun v => (T v).biUnion (fun x => through H {v,x})
  rw [← card_univ]
  apply byCover _ _ B
  · intro e he
    obtain ⟨hg,eq⟩ := mem_filter.mp he
    have mk (v x : V) (hv : v ∈ e) (hx : x ∈ e) (tx : x ∈ T v) :
        ∃ v ∈ univ, e ∈ B v := by
      refine ⟨v,mem_univ _,mem_biUnion.mpr ⟨x,tx,mem_filter.mpr ⟨hg,?_⟩⟩⟩
      exact insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hx⟩
    have run (v x y : V) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
        (u : e = {v,x,y}) (l : ¬ Expand H r {v,x}) (g : ¬Expand H r {v,y}) :
        ∃ v ∈ univ, e ∈ B v := by
      have ray : (x,y) ∈ rays H r v :=
        mem_filter.mpr ⟨mem_univ _,vx,vy,xy,u ▸ hg,l,g⟩
      rcases hits v _ ray with xx|yy
      · exact mk v x (by simp [u]) (by simp [u]) xx
      · exact mk v y (by simp [u]) (by simp [u]) yy
    have go (v x y : V) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
        (u : e = {v,x,y}) (l : ¬Expand H r {v,x}) : ∃ v ∈ univ, e ∈ B v := by
      by_cases lv : Expand H r {v,y}
      · by_cases lx : Expand H r {x,y}
        · exact mk v x (by simp [u]) (by simp [u])
            (inc v (mem_filter.mpr ⟨mem_univ _,vx,l,y,u ▸ hg,lv,lx⟩))
        · exact run x v y vx.symm xy vy (u.trans (insert_comm _ _ _))
            (by rwa [pair_comm]) lx
      · exact run v x y vx vy xy u l lv
    obtain ⟨v,x,y,a,b,c,u⟩ := card_eq_three.mp eq
    rcases oneLight sp a b c with l|l|l
    · exact go v x y a b c u l
    · exact go v y x b a c.symm (by rw [u,pair_comm x y]) l
    · exact go x y v c a.symm b.symm (by rw [u,insert_comm v x,pair_comm v y]) l
  · intro v _
    apply le_trans _ (Nat.mul_le_mul_right K (sz v))
    exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ K (fun x hx =>
      sp.code _ (card_pair (light v x hx).1) (light v x hx).2)).trans_eq (smul_eq_mul _ _))

theorem energy (sp : Sparse H r K) (bd : Bounded H t) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    (∑ e ∈ H, p^e.card) ≤
      Fintype.card V * (3*(t:ℝ)*K)*p^3 + Fintype.card V * ((Fintype.card V:ℝ)*K)*p^4 := by
  rw [← sum_filter_add_sum_filter_not H (fun e => e.card = 3)]
  apply add_le_add
  · apply le_trans (sum_le_card_nsmul _ _ (p^3) ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast triples sp bd) (by positivity)
    · intro e h
      rw [(mem_filter.mp h).2]
  · apply le_trans (sum_le_card_nsmul _ _ (p^4) ?_)
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (totalEdges sp)
    · intro e h
      obtain ⟨he,n⟩ := mem_filter.mp h
      have := (sp.rank e he).1
      exact pow_le_pow_of_le_one hp.le h1 (by omega)
end LooseRamsey
end
