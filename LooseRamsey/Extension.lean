module

public import LooseRamsey.Pruning
public import LooseRamsey.Starts

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Extending the paths and the excluded set
-/

open Finset
open scoped Classical
noncomputable section

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

/-- The selected steps indexed by their new and pairwise distinct
terminals. All outside vertices have a common system of positions. -/
structure Advance (J : Family V) (U D T : Finset V) (r l b : ℕ) where
  e : V → Finset V
  p : V → V
  z : V → V
  c : V → Fin r
  t : ℕ
  F : V → Finset V
  step : ∀ x ∈ T, e x ∈ J
  outside : ∀ x ∈ T, x ∉ U
  tip : ∀ x ∈ T, x ∈ e x
  base : ∀ x ∈ T, p x ∈ e x
  old : ∀ x ∈ T, p x ∈ U
  one : ∀ x ∈ T, Only (e x) U (p x)
  clean : ∀ x ∈ T, Disjoint (e x) D
  sole : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∉ e y
  inj : ∀ x ∈ T, Set.InjOn c ((↑(e x \ U)) : Set V)
  unique : ∀ x ∈ T, ∀ y ∈ T, p x ≠ p y → ∀ v ∈ e x, v ∈ e y → v ∉ U →
    ∀ u ∈ e x, u ∈ e y → u ∉ U → v = u
  det : t=0 → ∀ x ∈ T, ∀ y ∈ T, x ≠ y → p x = p y →
    ∀ v ∈ e x, v ∈ e y → v ∉ U → {y,v} ∈ J
  paired : 0 < t → Fits l t ∧
    (∀ x ∈ T, z x ∈ e x ∧ z x ∉ U ∧ {p x,z x} ∈ J ∧ Guard J {p x,z x} x l t (F x)) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → p x = p y → ∀ v ∈ e x, v ∈ e y → v ∉ U → v = z x) ∧
    margin r l*b^3*(T.image p).card ≤ T.card
  other : 0 < t → ∀ x ∈ T, x ≠ z x
  cost : ∀ x ∈ T, (F x).card ≤ l*costF l r
  self : ∀ x ∈ T, x ∉ F x
  sep : ∀ x ∈ T, ∀ y ∈ T, ∀ v ∈ F x, v ∈ e y → v ∈ e x
  grows : 2*b^2*U.card ≤ T.card

namespace Advance
variable (P : Advance J U D T r l b)

def excluded := D ∪ U ∪ T.biUnion (fun x => P.e x \ {x}) ∪ T.biUnion P.F
def trace (path : V → Finset V) (x : V) := path (P.p x) ∪ P.e x

lemma prior : D ⊆ P.excluded :=
  subset_union_left.trans (subset_union_left.trans subset_union_left)
lemma guard (m : x ∈ T) : P.F x ⊆ P.excluded :=
  fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨x,m,h⟩)
lemma ne (m : x ∈ T) : x ≠ P.p x := fun h => P.outside x m (h.symm ▸ P.old _ m)
lemma rest (m : x ∈ T) (v) (k : v ∈ P.e x) (d : v ≠ x) : v ∈ P.excluded :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
    ⟨x,m,mem_sdiff.mpr ⟨k,by simpa⟩⟩))

lemma miss : Disjoint P.excluded T := by
  refine disjoint_left.mpr ?_
  intro x m hx
  rcases mem_union.mp m with a|a
  · rcases mem_union.mp a with d|d
    · exact (mem_union.mp d).elim (disjoint_left.mp (P.clean _ hx) (P.tip _ hx)) (P.outside x hx)
    obtain ⟨y,hy,u⟩ := mem_biUnion.mp d
    exact P.sole x hx y hy (by simpa using (mem_sdiff.mp u).2) (mem_sdiff.mp u).1
  obtain ⟨y,hy,u⟩ := mem_biUnion.mp a
  by_cases d : x=y
  · subst y
    exact P.self _ hx u
  exact P.sole _ hx _ hy d (P.sep _ hy _ hx _ u (P.tip _ hx))

lemma past (old : Past U D path r h) (rank : ∀ e ∈ J, e.card ≤ r) :
    Past T P.excluded (P.trace path) r (h+1) := by
  refine ⟨P.miss,fun x m => mem_union_right _ (P.tip _ m),?_,?_⟩
  · intro x m v hv d
    rcases mem_union.mp hv with a|a
    · by_cases e : v=P.p x
      · exact P.rest m v (e.symm ▸ P.base _ m) d
      exact P.prior (old.inner _ (P.old _ m) _ a e)
    exact P.rest m v a d
  intro x m
  unfold trace
  apply (card_union_le _ _).trans
  rw [Nat.succ_mul,←add_assoc]
  exact Nat.add_le_add (old.size _ (P.old _ m)) (rank _ (P.step _ m))
end Advance
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

namespace Advance
variable (P : Advance J U D T r l b) {C C' : Finset (I ⊕ Fin r)}

def value (x : V) (i : Fin r) : ℕ :=
  if h : ∃ y ∈ P.e x \ U, P.c y = i then idx h.choose else Fintype.card V + idx x

def word (w : V → I → ℕ) (x : V) : I ⊕ Fin r → ℕ :=
  Sum.elim (w (P.p x)) (P.value x)

def proj (C : Finset (I ⊕ Fin r)) : Finset I :=
  univ.filter fun i => Sum.inl i ∈ C

def shared (C : Finset (I ⊕ Fin r)) := ∃ i, Sum.inr i ∈ C
def hit (C : Finset (I ⊕ Fin r)) := proj C = univ ∨ shared C
def double (C : Finset (I ⊕ Fin r)) := proj C = univ ∧ shared C

lemma val_of (hx : x ∈ T) (m : y ∈ P.e x) (o : y ∉ U) : P.value x (P.c y) = idx y := by
  have z : ∃ a ∈ P.e x \ U, P.c a = P.c y := ⟨_,mem_sdiff.mpr ⟨m,o⟩,rfl⟩
  rw [value,dite_eq_left z,P.inj _ hx z.choose_spec.1 (mem_sdiff.mpr ⟨m,o⟩) z.choose_spec.2]

lemma decode {i : Fin r} (ne : x ≠ y) (eq : P.value x i = P.value y i) :
    ∃ v ∈ P.e x, v ∈ P.e y ∧ v ∉ U ∧ P.c v = i := by
  have lt (v : V) : idx v < Fintype.card V := (Fintype.equivFin V v).isLt
  unfold value at eq
  split at eq <;> rename_i u <;> split at eq <;> rename_i t
  · have a := sameIdx eq
    exact ⟨_,(mem_sdiff.mp u.choose_spec.1).1,
      a.symm ▸ (mem_sdiff.mp t.choose_spec.1).1,(mem_sdiff.mp u.choose_spec.1).2,u.choose_spec.2⟩
  · have := lt u.choose;omega
  · have := lt t.choose;omega
  exact (ne (sameIdx (Nat.add_left_cancel eq))).elim

lemma inject (w : V → I → ℕ) (x) (hx : x ∈ T) (y) (hy : y ∈ T)
    (eq : ties (P.word w) x y = ties (P.word w) y y) : x = y := by
  by_contra ne
  have k : Sum.inr (P.c x) ∈ ties (P.word w) x y := by rw [eq];simp [ties]
  have m : P.value x (P.c x) = P.value y (P.c x) := (mem_filter.mp k).2
  obtain ⟨v,a,b,o,t⟩ := P.decode ne m
  have e : v=x := P.inj _ hx (mem_sdiff.mpr ⟨a,o⟩)
    (mem_sdiff.mpr ⟨P.tip _ hx,P.outside _ hx⟩) t
  exact P.sole x hx y hy ne (e ▸ b)

lemma proj_ties : proj (ties (P.word w) x y) = ties w (P.p x) (P.p y) := by
  ext i
  constructor
  · exact fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp h).2).2⟩
  exact fun h => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩

lemma project (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (hx : x ∈ T) (hy : y ∈ T) :
    proj (ties (P.word w) x y) = univ ↔ P.p x = P.p y := by
  rw [proj_ties]
  refine ⟨fun h => old _ (P.old _ hx) _ (P.old _ hy) (by rw [h];simp [ties]),?_⟩
  intro h;simp [h,ties]

lemma common (w : V → I → ℕ) (hx : x ∈ T) (hy : y ∈ T)
    (a : v ∈ P.e x) (c : v ∈ P.e y) (o : v ∉ U) :
    Sum.inr (P.c v) ∈ ties (P.word w) x y :=
  mem_filter.mpr ⟨mem_univ _,(P.val_of hx a o).trans (P.val_of hy c o).symm⟩

lemma touch (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (hx : x ∈ T) (hy : y ∈ T) :
    hit (ties (P.word w) x y) ↔ ¬Disjoint (P.e x) (P.e y) := by
  rw [hit,P.project old hx hy,not_disjoint_iff]
  by_cases eq : x = y
  · subst y;exact iff_of_true (.inl rfl) ⟨_,P.base _ hx,P.base _ hx⟩
  constructor
  · rintro (e|⟨i,m⟩)
    · exact ⟨_,P.base _ hx,e.symm ▸ P.base _ hy⟩
    obtain ⟨v,a,b,_⟩ := P.decode (i:=i) eq (mem_filter.mp m).2
    exact ⟨v,a,b⟩
  rintro ⟨v,a,b⟩
  by_cases h : v ∈ U
  · exact .inl ((P.one _ hx _ a h).symm.trans (P.one _ hy _ b h))
  exact .inr ⟨_,P.common w hx hy a b h⟩

lemma small_meet (hx : x ∈ T) (hy : y ∈ T) (n : P.p x ≠ P.p y)
    (a : v ∈ P.e x) (c : v ∈ P.e y) : v ≠ P.p x ∧ Only (P.e x) (P.e y) v := by
  have none (v) (i : v ∈ P.e x) (j : v ∈ P.e y) : v ∉ U :=
    fun h => n ((P.one _ hx _ i h).symm.trans (P.one _ hy _ j h))
  exact ⟨fun e => none _ a c (e.symm ▸ P.old _ hx),fun i h k =>
    P.unique _ hx _ hy n _ h k (none _ h k) _ a c (none _ a c)⟩

end Advance
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

namespace Advance
variable (P : Advance J U D T r l b) {C C' : Finset (I ⊕ Fin r)}

def num (φ : Finset I → ℕ) (C : Finset (I ⊕ Fin r)) :=
  if hit C then if 0 < P.t ∧ double C then P.t-1 else l-2 else φ (proj C)-2
def mark (M : Finset I → Prop) (C : Finset (I ⊕ Fin r)) :=
  if hit C then 0 < P.t ∧ double C else M (proj C)

lemma proj_inter (C C' : Finset (I ⊕ Fin r)) : proj (C ∩ C') = proj C ∩ proj C' := by
  ext i
  simp only [proj,mem_filter,mem_univ,true_and,mem_inter]

lemma double_mono (s : C ⊆ C') (d : double C) : double C' := by
  obtain ⟨e,i,m⟩ := d
  refine ⟨eq_univ_iff_forall.mpr (fun j => ?_),i,s m⟩
  have a : j ∈ proj C := by rw [e];exact mem_univ _
  exact mem_filter.mpr ⟨mem_univ _,s (mem_filter.mp a).2⟩

lemma away (hx : x ∈ T) (hy : y ∈ T) (d : Disjoint (P.e x) (P.e y)) :
    Disjoint (P.e x) (P.F y) :=
  disjoint_left.mpr fun _ hv h => disjoint_left.mp d hv (P.sep _ hy _ hx _ h hv)

lemma overlap (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (d : double (ties (P.word w) x y)) :
    P.p x = P.p y ∧ ∃ z ∈ P.e x, z ∈ P.e y ∧ z ∉ U := by
  obtain ⟨a,i,m⟩ := d
  obtain ⟨v,u,k,n,_⟩ := P.decode (i:=i) ne (mem_filter.mp m).2
  exact ⟨(P.project old hx hy).mp a,v,u,k,n⟩

lemma matched_data (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (pt : 0 < P.t) (d : double (ties (P.word w) x y)) :
    P.p x = P.p y ∧ P.z x = P.z y ∧
    (∀ v ∈ P.e x, v ∈ P.e y → v ∈ ({P.p x,P.z x} : Finset V)) ∧ Disjoint (P.e x) (P.F y) := by
  obtain ⟨p,v,a,c,o⟩ := P.overlap old hx hy ne d
  obtain ⟨_,m,t,_⟩ := P.paired pt
  have zz := (t _ hx _ hy ne p v a c o).symm.trans (t _ hy _ hx ne.symm p.symm v c a o)
  have inc (v) (j : v ∈ P.e x) (k : v ∈ P.e y) : v ∈ ({P.p x,P.z x} : Finset V) := by
    by_cases inU : v ∈ U
    · exact mem_insert.mpr (.inl (P.one _ hx _ j inU))
    exact mem_insert.mpr (.inr (mem_singleton.mpr (t _ hx _ hy ne p v j k inU)))
  refine ⟨p,zz,inc,disjoint_left.mpr ?_⟩
  intro i u f
  have e := inc i u (P.sep y hy x hx i f u)
  rw [p,zz] at e
  exact disjoint_left.mp (m _ hy).2.2.2.1 e f

lemma matched_cross (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) (pt : 0 < P.t)
    (d : double (ties (P.word w) x y)) (req : Need l P.t (n+1)) :
    Across J D (P.F y) (P.e x) (P.e y) (P.p x) y n := by
  obtain ⟨a,c,_,m⟩ := P.matched_data old hx hy ne pt d
  have u := (P.paired pt).2.1
  apply matched (P:= {P.p y,P.z y}) (P.step _ hx) _ _ m ((u _ hy).2.2.2.2.2 _ req)
  · rw [←a,←c]
    exact insert_subset (P.base _ hx) (singleton_subset_iff.mpr (u _ hx).1)
  exact insert_subset (P.base _ hy) (singleton_subset_iff.mpr (u _ hy).1)

lemma closing (old : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (no : NoCycle J l) (hl : 4 ≤ l)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (link : hit (ties (P.word w) x y)) (pos : 0 < P.num φ (ties (P.word w) x y)) :
    Across J D (P.F y) (P.e x) (P.e y) (P.p x) y (P.num φ (ties (P.word w) x y)) := by
  unfold num at pos ⊢
  rw [ite_eq_left link] at pos ⊢
  by_cases k : 0 < P.t ∧ double (ties (P.word w) x y)
  · rw [ite_eq_left k] at pos ⊢
    apply P.matched_cross old hx hy ne k.1 k.2
    exact ⟨by omega,.inl (by omega)⟩
  · rw [ite_eq_right k] at pos ⊢
    obtain ⟨z,a,c⟩ := not_disjoint_iff.mp ((P.touch old hx hy).mp link)
    have yx := P.sole y hy x hx ne.symm
    have zy : z ≠ y := fun eq => yx (eq ▸ a)
    by_cases o : Only (P.e x) (P.e y) z
    · exact direct no hl (P.step _ hx) (P.step _ hy) Subset.rfl a c (P.tip _ hy) zy o
    have same : P.p x = P.p y := by
      by_contra n
      exact o (P.small_meet hx hy n a c).2
    have share : ∃ v ∈ P.e x, v ∈ P.e y ∧ v ∉ U := by
      by_contra! none
      apply o
      intro v m b
      exact (P.one _ hx v m (none v m b)).trans (P.one _ hx z a (none z a c)).symm
    obtain ⟨v,m,b,u⟩ := share
    have dbl : double (ties (P.word w) x y) :=
      ⟨(P.project old hx hy).mpr same,_,P.common w hx hy m b u⟩
    have t : P.t = 0 := Nat.eq_zero_of_not_pos (fun p => k ⟨p,dbl⟩)
    refine direct no hl (P.step _ hx) (P.det t _ hx _ hy ne same v m b u)
      (insert_subset (P.tip _ hy) (singleton_subset_iff.mpr b)) m (by simp) (by simp)
      (fun e : v = y => yx (e ▸ m)) ?_
    intro i ik h
    rcases mem_insert.mp h with rfl|j
    · exact (yx ik).elim
    exact mem_singleton.mp j

end Advance
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

namespace Advance
variable (P : Advance J U D T r l b) {C C' : Finset (I ⊕ Fin r)}
variable (O : History J R₀ U D w path φ M₀ A r l g h b)
    (no : NoCycle J l) (hl : 4 ≤ l)

lemma hit_mono (s : C ⊆ C') (m : hit C) : hit C' := by
  rcases m with e|⟨i,k⟩
  · refine .inl (eq_univ_iff_forall.mpr fun j => ?_)
    have a : j ∈ proj C := by rw [e];exact mem_univ _
    exact mem_filter.mpr ⟨mem_univ _,s (mem_filter.mp a).2⟩
  exact .inr ⟨i,s k⟩

lemma top (m : hit C) : P.num φ C ≤ l-2 := by
  rw [num,ite_eq_left m]
  split
  · rename_i a
    have := (P.paired a.1).1.2.1
    omega
  exact le_rfl

include O no hl in
def frame : Frame J U D w φ T P.excluded (P.word w) (P.num φ) := by
  refine ⟨P.e,P.p,P.F,proj,hit,P.prior,fun _ => P.guard,P.step,P.old,P.base,P.tip,
    fun _ => P.ne,P.clean,fun _ => P.rest,P.sole,fun _ a _ b d _ => P.small_meet a b d,
    fun _ a _ b => P.away a b,proj_inter,fun _ _ _ _ => P.proj_ties,
    fun _ a _ b => P.project O.word a b,fun _ a _ b => P.touch O.word a b,?_,?_,?_⟩
  · intro C _ m;exact ite_eq_right m
  · intro C C' _ _ s m
    conv_rhs => rw [num,ite_eq_left m]
    by_cases k : 0 < P.t ∧ double C
    · rw [ite_eq_left k,num,ite_eq_left (hit_mono s m),ite_eq_left (And.intro k.1 (double_mono s k.2))]
    rw [ite_eq_right k]
    exact P.top (hit_mono s m)
  intro x hx y hy ne pos
  by_cases m : hit (ties (P.word w) x y)
  · exact P.closing O.word no hl hx hy ne m pos
  have d := of_not_not (mt (P.touch O.word hx hy).mpr m)
  have diff : P.p x ≠ P.p y := fun eq =>
    disjoint_left.mp d (P.base _ hx) (eq.symm ▸ P.base _ hy)
  have i : Seen U w (ties w (P.p x) (P.p y)) := ⟨_,P.old _ hx,_,P.old _ hy,diff,rfl⟩
  rw [num,ite_eq_right m,P.proj_ties] at pos ⊢
  apply separate (P.step _ hx) (P.step _ hy) d (P.base _ hx) (P.base _ hy) (P.tip _ hy)
    (P.ne hy) (P.clean _ hx) (P.clean _ hy)
  rw [Nat.sub_add_cancel (show 2 ≤ φ (ties w (P.p x) (P.p y)) by omega)]
  exact O.profile.ban _ i (by omega) _ (P.old _ hx) _ (P.old _ hy) diff rfl

include O no hl
lemma new_lengths (rg : g=0 ∨ Range l g) (bound : g+2*(h+1) < l) :
    Lengths T (P.word w) (P.num φ) (P.mark M₀) g (h+1) l := by
  apply (P.frame O no hl).lengths hl rg bound O.lengths
  · intro C _ m
    exact iff_of_eq (ite_eq_right m)
  · intro C _ m
    change hit C at m
    rw [num,mark,ite_eq_left m,ite_eq_left m]
    by_cases k : 0 < P.t ∧ double C
    · rw [ite_eq_left k]
      have u := (P.paired k.1).1
      exact .inl ⟨k,fun even => by have := u.2.2.2 even;omega,by have := u.2.2.1;omega⟩
    exact .inr ⟨k,ite_eq_right k⟩
  intro C C' _ _ s m a
  change hit C' at m
  rw [mark,ite_eq_left m] at a
  rw [mark,ite_eq_left (hit_mono s m)]
  exact ⟨a.1,double_mono s a.2⟩

end Advance
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

namespace Advance
variable (P : Advance J U D T r l b) {C C' : Finset (I ⊕ Fin r)}
variable (O : History J R₀ U D w path φ M₀ A r l g h b)
    (no : NoCycle J l) (hl : 4 ≤ l)

include O no hl
lemma recent (pt : 0 < P.t) (dbl : double C) :
    Nonempty (Track J T P.excluded R₀ (P.word w) C (P.trace path) r l (h+1) b (P.num φ C)) := by
  have hit : hit C := .inl dbl.1
  obtain ⟨fit,u,_,k⟩ := P.paired pt
  let X := P.frame O no hl
  refine ⟨⟨1,P.t,P.p,P.z,P.e,le_rfl,by omega,?_,fit.2.2.1,?_,
    fun _ a => O.ground (P.old _ a),?_,fun _ a => (u _ a).2.2.1,
    fun _ _ => subset_union_right,?_,?_,k⟩⟩
  · rw [num,ite_eq_left hit,ite_eq_left (And.intro pt dbl)]
    omega
  · intro j lo bound odd _ x hx y hy ne eq S p d
    have need : Need l P.t (j+1-2*1+1) := ⟨by omega,.inr ⟨odd,by omega⟩⟩
    exact P.matched_cross O.word hx hy ne pt (eq.symm ▸ dbl) need x (P.tip _ hx)
      (P.ne hx) (P.sole x hx y hy ne) S p (X.single hx d) (X.single hy d)
      (d.mono_right P.prior) (d.mono_right (P.guard hy))
  · exact fun _ a eq => (u _ a).2.1 (eq ▸ P.old _ a)
  · intro x hx v hv
    refine Route.one (P.step _ hx) ?_ (P.tip _ hx) ?_
    · exact (insert_subset (P.base _ hx) (singleton_subset_iff.mpr (u _ hx).1)) hv
    intro eq
    subst v
    rcases mem_insert.mp hv with a|a
    · exact P.ne hx a
    exact P.other pt _ hx (mem_singleton.mp a)
  intro x hx y hy ne eq
  obtain ⟨a,c,d,_⟩ := P.matched_data O.word hx hy ne pt (eq.symm ▸ dbl)
  refine ⟨a,c,?_⟩
  intro v hv m
  rcases mem_union.mp m with p|p
  · by_cases k : v = P.p y
    · exact mem_insert.mpr (.inl (k.trans a.symm))
    exact (disjoint_left.mp (P.clean _ hx) hv (O.prior.inner _ (P.old _ hy) _ p k)).elim
  exact d v hv p

lemma older (cold : ¬hit C)
    (R : Track J U D R₀ w (proj C) path r l h b (φ (proj C))) :
    Nonempty (Track J T P.excluded R₀ (P.word w) C (P.trace path) r l (h+1) b (P.num φ C)) := by
  let X := P.frame O no hl
  have dis (x) (hx : x ∈ T) (y) (hy : y ∈ T) (eq : ties (P.word w) x y = C) :
      Disjoint (P.e x) (P.e y) := X.away_eq hx hy eq cold
  have old (x) (hx : x ∈ T) (y) (hy : y ∈ T) (eq : ties (P.word w) x y = C) :
      P.p x ≠ P.p y ∧ ties w (P.p x) (P.p y) = proj C :=
    ⟨X.diff hx hy (dis x hx y hy eq),by rw [←eq,P.proj_ties]⟩
  have only (x) (hx : x ∈ T) (y) (hy : y ∈ T) : Only (path (P.p x)) (P.e y) (P.p x) := by
    intro v hv m
    by_contra ne
    exact disjoint_left.mp (P.clean _ hy) m (O.prior.inner _ (P.old _ hx) _ hv ne)
  refine ⟨⟨R.i+1,R.t,R.owner ∘ P.p,R.mate ∘ P.p,fun x => R.leg (P.p x) ∪ P.e x,
    by omega,Nat.succ_le_succ R.age,?_,R.gap,?_,fun _ a => R.inside _ (P.old _ a),
    fun _ a => R.diff _ (P.old _ a),fun _ a => R.pair _ (P.old _ a),
    fun _ a => union_subset_union (R.incl _ (P.old _ a)) Subset.rfl,?_,?_,?_⟩⟩
  · rw [num,ite_eq_right cold]
    have := R.length
    omega
  · intro j lo bound odd m x hx y hy _ eq S p d
    obtain ⟨u,v⟩ := old _ hx _ hy eq
    apply R.short j lo bound odd (by omega) _ (P.old _ hx) _ (P.old _ hy) u v (P.e x ∪ S ∪ P.e y)
    · rw [show j+1-2*R.i = j+1-2*(R.i+1)+2 by omega]
      exact bothEnds (P.step _ hx) (P.step _ hy) (dis _ hx _ hy eq) (P.base _ hx)
        (P.tip _ hx) (P.ne hx) (P.base _ hy) (P.tip _ hy) (P.ne hy) p (X.single hx d) (X.single hy d)
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨P.clean _ hx,d.mono_right P.prior⟩,P.clean _ hy⟩
  · intro x hx v m
    exact (R.walk _ (P.old _ hx) _ m).snoc (P.step _ hx) (P.base _ hx) (P.tip _ hx) (P.ne hx).symm
      ((only _ hx _ hx).sub (R.incl _ (P.old _ hx)) Subset.rfl)
  · intro x hx y hy _ eq
    obtain ⟨u,v⟩ := old _ hx _ hy eq
    obtain ⟨a,c,k⟩ := R.common _ (P.old _ hx) _ (P.old _ hy) u v
    refine ⟨a,c,?_⟩
    intro i hi m
    rcases mem_union.mp hi with q|q <;> rcases mem_union.mp m with z|z
    · exact k i q z
    · exact (u (((only _ hx _ hy i (R.incl _ (P.old _ hx) q) z).symm).trans
        (P.one _ hy _ z (by rw [only _ hx _ hy i (R.incl _ (P.old _ hx) q) z];exact P.old _ hx)))).elim
    · have b := only _ hy _ hx i z q
      exact (u ((P.one _ hx _ q (by rw [b];exact P.old _ hy)).symm.trans b)).elim
    exact (disjoint_left.mp (dis _ hx _ hy eq) q z).elim
  have sub : T.image (R.owner ∘ P.p) ⊆ U.image R.owner := by
    rw [←image_image];exact image_mono _ (image_subset_iff.mpr P.old)
  rw [show 2*(R.i+1)+1=2*R.i+1+2 by omega,pow_add]
  apply le_trans _ P.grows
  calc
    _ = b^2*(margin r l*b^(2*R.i+1)*(T.image (R.owner ∘ P.p)).card) := by ring
    _ ≤ b^2*U.card := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card sub)).trans R.few)
    _ ≤ _ := by rw [mul_assoc];omega

end Advance
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

variable {b t i : ℕ} {path : V → Finset V} {R₀ : Finset V}

namespace Advance
variable (P : Advance J U D T r l b) {C C' : Finset (I ⊕ Fin r)}
variable (O : History J R₀ U D w path φ M₀ A r l g h b)
    (no : NoCycle J l) (hl : 4 ≤ l)

lemma spend (rank : ∀ e ∈ J, e.card ≤ r) (pb : 0 < b)
    (spent : D.card ≤ allowance l r h * U.card) :
    P.excluded.card ≤ allowance l r (h+1) * T.card := by
  have u : U.card ≤ T.card := le_trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*b^2)) P.grows
  have m := spent.trans (Nat.mul_le_mul_left _ u)
  have a := total T (fun x => P.e x \ {x}) (n:=r) fun x i =>
    (card_le_card sdiff_subset).trans (rank _ (P.step _ i))
  have c := total T P.F P.cost
  unfold excluded
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) c).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) a) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add m u) _) _).trans
  unfold allowance;exact le_of_eq (by ring)

include O in
lemma previous (s : ∀ x ∈ T, P.e x ∈ E ∧ f (P.e x) = P.p x)
    (clean : Clean E U f w l r (Regular U w φ M₀ g))
    (a : Allowed T (P.word w) (P.num φ) (P.mark M₀) g l r C)
    (d : proj C ≠ univ) (m : hit C) : Regular U w φ M₀ g (proj C) := by
  obtain ⟨S,sub,sz,q⟩ := a.2
  obtain ⟨i,hi⟩ := m.resolve_left d
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by unfold threshold at sz;omega)
  have val (v) (hv : v ∈ S) (diff : x ≠ v) : P.value x i = P.value v i :=
    (mem_filter.mp (show Sum.inr i ∈ ties (P.word w) x v by rw [q _ hx _ hv diff];exact hi)).2
  obtain ⟨v,u,_,out,k⟩ := P.decode ne (val y hy ne)
  apply clean _ (S.image P.e) (image_subset_iff.mpr (fun _ a => (s _ (sub a)).1))
  · rw [card_image_of_injOn]
    · exact sz
    intro x hx y hy eq
    by_contra n
    exact P.sole _ (sub hx) _ (sub hy) n (by rw [←eq];exact P.tip _ (sub hx))
  refine ⟨v,out,?_,?_⟩
  · intro e j
    obtain ⟨b,bm,rfl⟩ := mem_image.mp j
    by_cases same : x = b
    · exact same ▸ u
    obtain ⟨p,h₁,h₂,o,t⟩ := P.decode same (val b bm same)
    have z : p = v := P.inj _ (sub hx) (mem_sdiff.mpr ⟨h₁,o⟩)
      (mem_sdiff.mpr ⟨u,out⟩) (t.trans k.symm)
    exact z ▸ h₂
  intro e he e' he' n
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he'
  have eq := q _ hp _ hb (fun t => n (congrArg P.e t))
  rw [(s _ (sub hp)).2,(s _ (sub hb)).2]
  exact ⟨fun t => d (eq ▸ (P.project O.word (sub hp) (sub hb)).mpr t),by rw [←eq,P.proj_ties]⟩

include O no hl in
theorem extend (rg : g=0 ∨ Range l g) (bound : g+2*(h+1) < l) (pb : 0 < b)
    (rank : ∀ e ∈ J, e.card ≤ r) (ground : T ⊆ R₀)
    (s : ∀ x ∈ T, P.e x ∈ E ∧ f (P.e x) = P.p x)
    (clean : Clean E U f w l r (Regular U w φ M₀ g)) :
    Valid J R₀ T r l g (h+1) b := by
  let X := P.frame O no hl
  have len := P.new_lengths O no hl rg bound
  have good : Sound T (P.word w) (P.num φ) (P.mark M₀)
      (Allowed T (P.word w) (P.num φ) (P.mark M₀) g l r) g := fun _ a => a.1
  refine ⟨I ⊕ Fin r,inferInstance,inferInstance,P.excluded,P.word w,P.trace path,P.num φ,
    P.mark M₀,⟨?_,P.inject w,ground,P.spend rank pb O.spent,P.past O.prior rank,
    X.profile O.profile (fun _ _ => P.top),len,good,?_,?_⟩⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Nat.succ_mul]
    have := O.size
    omega
  · intro top L M a c seen low
    refine X.detour rg top O.profile O.lengths len good ?_ ?_ a c seen low
    · intro C _ m
      exact iff_of_eq (ite_eq_right m)
    intro C d u m
    exact (P.previous O s clean d u m).2.2
  intro C seen mark
  by_cases t : hit C
  · rw [Advance.mark,ite_eq_left t] at mark
    exact P.recent O no hl mark.1 mark.2
  rw [Advance.mark,ite_eq_right t] at mark
  obtain ⟨R⟩ := O.data _ (X.seen_up seen t) mark
  exact P.older O no hl t R
end Advance
end LooseRamsey.Cyc
