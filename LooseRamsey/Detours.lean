module

public import LooseRamsey.Terminals
public import LooseRamsey.LayerCount

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Forbidden lengths and detours
-/

open Finset
open scoped Classical
noncomputable section

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

def Trio (w : V → I → ℕ) (X Y : Finset I) (v x y : V) : Prop :=
  v ≠ x ∧ v ≠ y ∧ x ≠ y ∧ ties w v x = X ∧ ties w v y = Y ∧ ties w x y = X ∩ Y

def Turn (J : Family V) (U D : Finset V) (w : V → I → ℕ)
    (X Y : Finset I) (n : ℕ) : Prop :=
  ∀ v ∈ U, ∀ x ∈ U, ∀ y ∈ U, Trio w X Y v x y → Ban J (insert v D) x y n

def Seen (U : Finset V) (w : V → I → ℕ) (X : Finset I) :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ties w x y = X

structure Profile (J : Family V) (U D : Finset V) (w : V → I → ℕ)
    (φ : Finset I → ℕ) (l : ℕ) : Prop where
  max : ∀ X, Seen U w X → φ X ≤ l-2
  ban : ∀ X, Seen U w X → 0 < φ X → Forbid J U D w X (φ X)
  turn : ∀ X Y, Seen U w X → Seen U w Y → Seen U w (X ∩ Y) →
    3 ≤ φ X → 3 ≤ φ Y → φ (X ∩ Y) < φ X → φ (X ∩ Y) < φ Y →
    Turn J U D w X Y (φ X-1) ∨ Turn J U D w Y X (φ Y-1)

/-- A path may enter at any vertex z of the first step except the parent,
provided it misses the rest of that step. The forbidden set F belongs
to the terminal x. -/
def Across (J : Family V) (D F e a : Finset V) (p x : V) (n : ℕ) :=
  ∀ z ∈ e, z ≠ p → z ∉ a → ∀ S, Route J z x n S →
    Only e S z → Only a S x → Disjoint S D → Disjoint S F → False

/-- A closing pair or a whole closing edge. -/
lemma direct (no : NoCycle J l) (hl : 4 ≤ l) (m : e ∈ J)
    {h : Finset V} (k : h ∈ J) (s : h ⊆ T) (c : v ∈ e) (ch : v ∈ h)
    (tx : x ∈ h) (_vx : v ≠ x) (one : Only e h v) :
    Across J D Z e T y x (l-2) := by
  intro z a _ out S p o u _ _
  have ne : z ≠ v := fun eq => out (eq.symm ▸ s ch)
  have path := (Route.one m c a ne.symm).join p o
  refine no path (by omega) k ch tx ?_
  intro i hi g
  rcases mem_union.mp hi with b|b
  · exact .inl (one _ b g)
  exact .inr (u _ (s g) b)

/-- At a matched meeting the whole first step is used. -/
lemma matched {P : Finset V} (edge : e ∈ J) (se : P ⊆ e) (st : P ⊆ T)
    (off : Disjoint e Z)
    (hit : ∀ S, Disjoint S Z → (∀ u ∈ P, Route J u x (n+1) S) → False) :
    Across J D Z e T y x n := by
  intro z hz _ out S p o _ _ d
  apply hit (e ∪ S) (disjoint_union_left.mpr ⟨off,d⟩)
  intro u hu
  have ne : u ≠ z := fun eq => out (eq ▸ st hu)
  rw [Nat.add_comm]
  exact (Route.one edge (se hu) hz ne).join p o

lemma bothEnds (m : e ∈ J) (k : T ∈ J) (d : Disjoint e T)
    (a : v ∈ e) (hz : z ∈ e) (ne : z ≠ v) (b : y ∈ T) (tx : x ∈ T) (xy : x ≠ y)
    (p : Route J z x n S) (o : Only e S z) (u : Only T S x) :
    Route J v y (n+2) (e ∪ S ∪ T) := by
  rw [show n+2=1+n+1 by omega]
  refine ((Route.one m a hz ne.symm).join p o).snoc k tx b xy ?_
  intro i hi h
  rcases mem_union.mp hi with g|g
  · exact (disjoint_left.mp d g h).elim
  exact u _ h g

lemma separate (m : e ∈ J) (k : T ∈ J) (d : Disjoint e T)
    (a : v ∈ e) (b : y ∈ T) (tx : x ∈ T) (xy : x ≠ y)
    (u : Disjoint e D) (w : Disjoint T D) (ban : Ban J D v y (n+2)) :
    Across J D Z e T v x n := by
  intro z hz ne _ S p o t g _
  exact ban _ (bothEnds m k d a hz ne b tx xy p o t)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨u,g⟩,w⟩)
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

/-- Incidence and separation data for the most recent layer. -/
structure Frame (J : Family V) (U D : Finset V) (w : V → I → ℕ) (φ : Finset I → ℕ)
    (U' D' : Finset V) (w' : V → I' → ℕ) (φ' : Finset I' → ℕ) where
  e : V → Finset V
  parent : V → V
  F : V → Finset V
  proj : Finset I' → Finset I
  meet : Finset I' → Prop
  prev : D ⊆ D'
  guard : ∀ x ∈ U', F x ⊆ D'
  edge : ∀ x ∈ U', e x ∈ J
  old : ∀ x ∈ U', parent x ∈ U
  src : ∀ x ∈ U', parent x ∈ e x
  dst : ∀ x ∈ U', x ∈ e x
  ne : ∀ x ∈ U', x ≠ parent x
  clean : ∀ x ∈ U', Disjoint (e x) D
  rest : ∀ x ∈ U', ∀ v ∈ e x, v ≠ x → v ∈ D'
  terminal : ∀ x ∈ U', ∀ y ∈ U', x ≠ y → x ∉ e y
  unique : ∀ x ∈ U', ∀ y ∈ U', parent x ≠ parent y →
    ∀ z ∈ e x, z ∈ e y → z ≠ parent x ∧ Only (e x) (e y) z
  away : ∀ x ∈ U', ∀ y ∈ U', Disjoint (e x) (e y) → Disjoint (e x) (F y)
  inter : ∀ L M, proj (L ∩ M) = proj L ∩ proj M
  word : ∀ x ∈ U', ∀ y ∈ U', proj (ties w' x y) = ties w (parent x) (parent y)
  eq : ∀ x ∈ U', ∀ y ∈ U', proj (ties w' x y) = univ ↔ parent x = parent y
  touch : ∀ x ∈ U', ∀ y ∈ U', meet (ties w' x y) ↔ ¬Disjoint (e x) (e y)
  dec : ∀ L, Seen U' w' L → ¬meet L → φ' L = φ (proj L)-2
  dom : ∀ L M, Seen U' w' L → Seen U' w' M → L ⊆ M → meet L → φ' M ≤ φ' L
  cross : ∀ v ∈ U', ∀ x ∈ U', v ≠ x → 0 < φ' (ties w' v x) →
    Across J D (F x) (e v) (e x) (parent v) x (φ' (ties w' v x))

namespace Frame
variable (P : Frame J U D w φ U' D' w' φ')
include P

lemma single (hx : x ∈ U') (h : Disjoint S D') : Only (P.e x) S x := by
  intro i hi k
  by_contra ne
  exact disjoint_left.mp h k (P.rest x hx i hi ne)

lemma ban (pos : 0 < φ' L) : Forbid J U' D' w' L (φ' L) := by
  intro v hv x hx ne eq S q d
  subst L
  exact P.cross v hv x hx ne pos v (P.dst v hv) (P.ne v hv)
    (P.terminal v hv x hx ne) S q (P.single hv d) (P.single hx d)
    (Disjoint.mono_right P.prev d) (Disjoint.mono_right (P.guard x hx) d)

lemma diff (hx : x ∈ U') (hy : y ∈ U') (d : Disjoint (P.e x) (P.e y)) :
    P.parent x ≠ P.parent y :=
  fun e => disjoint_left.mp d (P.src _ hx) (e.symm ▸ P.src _ hy)

lemma away_eq (hx : x ∈ U') (hy : y ∈ U') (eq : ties w' x y = L)
    (h : ¬P.meet L) : Disjoint (P.e x) (P.e y) := by
  subst L
  exact of_not_not (fun a => h ((P.touch _ hx _ hy).mpr a))

lemma full (h : Seen U' w' L) (a : P.proj L = univ) : P.meet L := by
  obtain ⟨x,hx,y,hy,_,rfl⟩ := h
  exact (P.touch _ hx _ hy).mpr (fun d => P.diff hx hy d ((P.eq _ hx _ hy).mp a))

lemma seen (h : Seen U' w' L) (a : P.proj L ≠ univ) : Seen U w (P.proj L) := by
  obtain ⟨x,hx,y,hy,_,rfl⟩ := h
  exact ⟨_,P.old _ hx,_,P.old _ hy,fun e => a ((P.eq _ hx _ hy).mpr e),
    (P.word _ hx _ hy).symm⟩

/-- Turn across the private intersection of the last steps to v and y.
The path from x to y must avoid v in addition to the excluded set. -/
lemma pivot (pos : 3 ≤ φ' L) (d : ¬P.meet (L ∩ M)) (touch : P.meet M)
    (diff : P.proj M ≠ univ) : Turn J U' D' w' L M (φ' L-1) := by
  intro v hv x hx y hy trio S p k
  obtain ⟨vx,vy,_,eq,g,r⟩ := trio
  have xy := P.away_eq hx hy r d
  have both : ¬Disjoint (P.e v) (P.e y) := (P.touch _ hv _ hy).mp (g.symm ▸ touch)
  obtain ⟨z,hz,zy⟩ := not_disjoint_iff.mp both
  obtain ⟨ne,one⟩ := P.unique v hv y hy (fun h => diff (by rw [←g];exact (P.eq _ hv _ hy).mpr h))
    z hz zy
  have sub : Disjoint S D' := Disjoint.mono_right (subset_insert _ _) k
  have q := (Route.one (P.edge y hy) zy (P.dst y hy)
    (show z ≠ y from fun t => P.terminal y hy v hv vy.symm (t ▸ hz))).join p.rev (P.single hy sub)
  rw [show 1+(φ' L-1) = φ' L by omega] at q
  have cross := P.cross v hv x hx vx (eq.symm ▸ (by omega : 0 < φ' L))
  rw [eq] at cross
  refine cross z hz ne (fun h => disjoint_left.mp xy h zy) _ q ?_ ?_
    (disjoint_union_left.mpr ⟨P.clean _ hy,Disjoint.mono_right P.prev sub⟩)
    (disjoint_union_left.mpr ⟨P.away y hy x hx xy.symm,Disjoint.mono_right (P.guard x hx) sub⟩)
  · intro i hi m
    rcases mem_union.mp m with a|a
    · exact one i hi a
    have t := P.single hv sub i hi a
    exact (disjoint_left.mp k a (mem_insert.mpr (.inl t))).elim
  intro i hi m
  rcases mem_union.mp m with a|a
  · exact (disjoint_left.mp xy hi a).elim
  exact P.single hx sub i hi a
end Frame
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

namespace Frame
variable (P : Frame J U D w φ U' D' w' φ')
include P

/-- Pull the extreme terminals back one step. Their parents are different
from the middle parent, which the extended route therefore still avoids. -/
lemma lift_turn (d : ¬P.meet (L ∩ M)) (a : P.proj L ≠ univ) (b : P.proj M ≠ univ)
    (turn : Turn J U D w (P.proj L) (P.proj M) (n+2)) :
    ∀ v ∈ U', ∀ x ∈ U', ∀ y ∈ U', Trio w' L M v x y → Ban J D' x y n := by
  intro v hv x hx y hy tri S p dis
  obtain ⟨vx,vy,_,eq,g,r⟩ := tri
  have xy := P.away_eq hx hy r d
  have px : P.parent v ≠ P.parent x := fun e => a (by rw [←eq];exact (P.eq _ hv _ hx).mpr e)
  have py : P.parent v ≠ P.parent y := fun e => b (by rw [←g];exact (P.eq _ hv _ hy).mpr e)
  have parent : ∀ i ∈ U', P.parent v ≠ P.parent i → Disjoint (P.e i) (insert (P.parent v) D) := by
    intro i hi ne
    apply disjoint_left.mpr
    intro t m k
    rcases mem_insert.mp k with e|o
    · subst t
      exact (P.unique v hv i hi ne _ (P.src v hv) m).1 rfl
    exact disjoint_left.mp (P.clean _ hi) m o
  have miss : Disjoint S (insert (P.parent v) D) := Disjoint.mono_right
    (insert_subset (P.rest v hv _ (P.src v hv) (P.ne v hv).symm) P.prev) dis
  have q := bothEnds (P.edge x hx) (P.edge y hy) xy (P.src _ hx) (P.dst _ hx) (P.ne _ hx)
    (P.src _ hy) (P.dst _ hy) (P.ne _ hy) p (P.single hx dis) (P.single hy dis)
  refine turn _ (P.old v hv) _ (P.old x hx) _ (P.old y hy)
    ⟨px,py,P.diff hx hy xy,?_,?_,?_⟩ _ q
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨parent _ hx px,miss⟩,parent _ hy py⟩)
  · rw [←eq,P.word _ hv _ hx]
  · rw [←g,P.word _ hv _ hy]
  rw [←P.inter,←r,P.word _ hx _ hy]

lemma turn_aux (old : Profile J U D w φ l)
    (i : Seen U' w' L) (j : Seen U' w' M) (s : Seen U' w' (L ∩ M))
    (d : ¬P.meet (L ∩ M)) (a : P.proj L ≠ univ) (b : P.proj M ≠ univ)
    (c : 3 ≤ φ (P.proj L)) (e : 3 ≤ φ (P.proj M))
    (x : φ (P.proj (L ∩ M)) < φ (P.proj L))
    (y : φ (P.proj (L ∩ M)) < φ (P.proj M)) :
    Turn J U D w (P.proj L) (P.proj M) (φ (P.proj L)-1) ∨
    Turn J U D w (P.proj M) (P.proj L) (φ (P.proj M)-1) := by
  have z := P.seen s (fun eq => d (P.full s eq))
  rw [P.inter] at z x y
  exact old.turn _ _ (P.seen i a) (P.seen j b) z c e x y

lemma turn (old : Profile J U D w φ l)
    (i : Seen U' w' L) (j : Seen U' w' M) (s : Seen U' w' (L ∩ M))
    (c : 3 ≤ φ' L) (e : 3 ≤ φ' M)
    (x : φ' (L ∩ M) < φ' L) (y : φ' (L ∩ M) < φ' M) :
    Turn J U' D' w' L M (φ' L-1) ∨ Turn J U' D' w' M L (φ' M-1) := by
  have d : ¬P.meet (L ∩ M) := fun h => x.not_ge (P.dom _ _ s i inter_subset_left h)
  have ds : ¬P.meet (M ∩ L) := by rwa [inter_comm]
  have eq := P.dec _ s d
  have pi := P.inter L M
  by_cases t : P.meet M
  · by_cases b : P.proj M = univ
    case neg => exact .inl (P.pivot c d t b)
    rw [b,inter_univ] at pi
    have a : P.proj L ≠ univ := fun n => d (P.full s (pi.trans n))
    by_cases u : P.meet L
    · exact .inr (P.pivot e ds u a)
    rw [P.dec _ i u,eq,pi] at x
    omega
  have b : P.proj M ≠ univ := fun h => t (P.full j h)
  by_cases u : P.meet L
  · have a : P.proj L ≠ univ := by
      intro f
      rw [f,univ_inter] at pi
      rw [P.dec _ j t,eq,pi] at y
      omega
    exact .inr (P.pivot e ds u a)
  have a : P.proj L ≠ univ := fun h => u (P.full i h)
  have dl := P.dec _ i u
  have dm := P.dec _ j t
  rcases P.turn_aux old i j s d a b (by omega) (by omega) (by omega) (by omega) with k|k
  · rw [show φ (P.proj L)-1=φ' L-1+2 by omega] at k
    exact .inl fun v hv x hx y hy tri T q m =>
      P.lift_turn d a b k v hv x hx y hy tri T q (Disjoint.mono_right (subset_insert _ _) m)
  rw [show φ (P.proj M)-1=φ' M-1+2 by omega] at k
  exact .inr fun v hv x hx y hy tri T q m =>
    P.lift_turn ds b a k v hv x hx y hy tri T q (Disjoint.mono_right (subset_insert _ _) m)

lemma broken (old : Profile J U D w φ l)
    (i : Seen U' w' L) (j : Seen U' w' M) (s : Seen U' w' (L ∩ M))
    (d : ¬P.meet (L ∩ M))
    (small : φ' (L ∩ M) ≤ 2)
    (a : P.proj L ≠ univ) (b : P.proj M ≠ univ)
    (c : 7 ≤ φ (P.proj L)) (e : 7 ≤ φ (P.proj M))
    (x : φ (P.proj L)%2 = 1) (y : φ (P.proj M)%2 = 1) :
    Broken J U' D' w' l L M ∨ Broken J U' D' w' l M L := by
  have k := P.dec _ s d
  rcases P.turn_aux old i j s d a b (by omega) (by omega) (by omega) (by omega) with q|q
  · left
    have h := old.max _ (P.seen i a)
    rw [show φ (P.proj L)-1 = φ (P.proj L)-3+2 by omega] at q
    refine ⟨φ (P.proj L)-3,by omega,by omega,by omega,?_⟩
    rintro ⟨v,hv,x,hx,y,hy,m,n,f,t,o,r,T,p,z⟩
    exact P.lift_turn d a b q v hv x hx y hy ⟨m,n,f,t,o,r⟩ T p z
  right
  have h := old.max _ (P.seen j b)
  rw [show φ (P.proj M)-1 = φ (P.proj M)-3+2 by omega] at q
  refine ⟨φ (P.proj M)-3,by omega,by omega,by omega,?_⟩
  rintro ⟨v,hv,x,hx,y,hy,m,n,f,t,o,r,T,p,z⟩
  exact P.lift_turn (by rwa [inter_comm]) b a q v hv x hx y hy ⟨m,n,f,t,o,r⟩ T p z
end Frame
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

/-- M records that the first meeting in reverse order was a matched
one. An ordinary meeting strictly closer than the oldest level gives
the extra two in the bound in the main case. -/
structure Lengths (U : Finset V) (w : V → I → ℕ) (φ : Finset I → ℕ)
    (M : Finset I → Prop) (g h l : ℕ) : Prop where
  even : ∀ X, Seen U w X → l%2=0 → g%2=0 → φ X%2=0
  main : ∀ X, Seen U w X → g=0 → ¬M X → l ≤ φ X+2*h
  inner : ∀ X Y, Seen U w X → Seen U w Y → Y ⊆ X →
    g=0 → ¬M X → φ Y+2*h < l → l+2 ≤ φ X+2*h
  rev : ∀ X, Seen U w X → 0 < g →
    l ≤ φ X+g+2*h ∧ (φ X = l-(g+2*h) ∨ l ≤ φ X+l/2+2*h)
  root : ∀ X, Seen U w X → g=0 → 0 < h

def Sound (U : Finset V) (w : V → I → ℕ) (φ : Finset I → ℕ)
    (M A : Finset I → Prop) (g : ℕ) :=
  ∀ X, A X → Seen U w X ∧ 3 ≤ φ X ∧ φ X%2=1 ∧ (g=0 → M X → 7 ≤ φ X)

namespace Frame
variable (P : Frame J U D w φ U' D' w' φ')
include P

lemma seen_up (i : Seen U' w' L) (q : ¬P.meet L) : Seen U w (P.proj L) :=
  P.seen i (fun e => q (P.full i e))

/-- Numerical induction for one extension. -/
lemma lengths (hr : 4 ≤ l) (rg : g=0 ∨ Range l g) (b : g+2*(h+1) < l)
    (old : Lengths U w φ M₀ g h l)
    (stay : ∀ L, Seen U' w' L → ¬P.meet L → (M₁ L ↔ M₀ (P.proj L)))
    (value : ∀ L, Seen U' w' L → P.meet L →
      (M₁ L ∧ (l%2=0 → φ' L%2=0) ∧ l ≤ φ' L+l/2+2) ∨ (¬M₁ L ∧ φ' L = l-2))
    (stick : ∀ L T, Seen U' w' L → Seen U' w' T → T ⊆ L → P.meet T → M₁ T → M₁ L) :
    Lengths U' w' φ' M₁ g (h+1) l := by
  constructor
  · intro L i a u
    by_cases e : P.meet L
    · rcases value _ i e with k|k
      · exact k.2.1 a
      omega
    have := old.even _ (P.seen_up i e) a u
    rw [P.dec L i e]
    omega
  · intro L i a u
    by_cases e : P.meet L
    · have := (value _ i e).resolve_left (fun q => u q.1)
      omega
    have := old.main _ (P.seen_up i e) a (mt (stay _ i e).mpr u)
    have := P.dec _ i e
    omega
  · intro L T i j s a u low
    by_cases e : P.meet L
    · have := (value _ i e).resolve_left (fun q => u q.1)
      by_cases m : P.meet T
      · have := (value _ j m).resolve_left (fun q => u (stick _ _ i j s m q.1))
        omega
      have := old.root _ (P.seen_up j m) a
      omega
    have m : ¬P.meet T := by
      intro z
      have full := P.dom _ _ j i s z
      have low' := old.main _ (P.seen_up i e) a (mt (stay _ i e).mpr u)
      have := P.dec _ i e
      omega
    have sub : P.proj T ⊆ P.proj L :=
      inter_eq_left.mp (by rw [←P.inter,inter_eq_left.mpr s])
    have dl := P.dec _ i e
    have dt := P.dec _ j m
    have := old.inner _ _ (P.seen_up i e) (P.seen_up j m) sub a (mt (stay _ i e).mpr u)
      (by omega)
    omega
  · intro L i pg
    have k := (rg.resolve_left pg.ne').2.2.1
    by_cases e : P.meet L
    · rcases value _ i e with v|v <;> omega
    have := old.rev _ (P.seen_up i e) pg
    rw [P.dec _ i e]
    omega
  · intros;omega

/-- Omit the last step. An odd permitted group which did not have
disjoint last steps has already been pruned one layer earlier. -/
lemma projection (rg : g=0 ∨ Range l g) (size : g+2*(h+1)+2 ≤ l)
    (o : Lengths U w φ M₀ g h l) (v : Lengths U' w' φ' M₁ g (h+1) l)
    (good : Sound U' w' φ' M₁ A' g)
    (stay : ∀ L, Seen U' w' L → ¬P.meet L → (M₁ L ↔ M₀ (P.proj L)))
    (prev : ∀ L, A' L → P.proj L ≠ univ → P.meet L →
      φ (P.proj L)%2=1 ∧ (g=0 → M₀ (P.proj L) → 7 ≤ φ (P.proj L)))
    (i : A' L) (j : Seen U' w' M) (s : M ⊆ L) (d : ¬P.meet M)
    (small : φ' M ≤ 2) (a : P.proj L ≠ univ) :
    7 ≤ φ (P.proj L) ∧ φ (P.proj L)%2 = 1 := by
  obtain ⟨m,b,c,t⟩ := good _ i
  have hp := P.seen m a
  have z := P.seen_up j d
  have dec := P.dec _ j d
  have e := v.even _ m
  have sub : P.proj M ⊆ P.proj L :=
    inter_eq_left.mp (by rw [←P.inter,inter_eq_left.mpr s])
  have u : φ (P.proj L)%2=1 ∧ (g=0 → M₀ (P.proj L) → 7 ≤ φ (P.proj L)) := by
    by_cases k : P.meet L
    · exact prev _ i a k
    have eq := P.dec _ m k
    exact ⟨by omega,fun eg h => by have := t eg ((stay _ m k).mpr h);omega⟩
  refine ⟨?_,u.1⟩
  rcases rg with zero|gr
  · have el : l%2=1 := by omega
    by_cases p : M₀ (P.proj L)
    · exact u.2 zero p
    have := o.inner _ _ hp z sub zero p (by omega)
    omega
  have pg : 0 < g := by have := gr.1;omega
  have h₁ := v.rev _ j pg
  have h₂ := o.rev _ hp pg
  have h₃ := gr.2.2.2
  omega

end Frame
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {I' : Type} [Fintype I'] [DecidableEq I']
    {w' : V → I' → ℕ} {U' D' : Finset V} {φ : Finset I → ℕ} {φ' : Finset I' → ℕ}
    {L M : Finset I'}

variable {g h : ℕ} {A : Finset I → Prop} {A' : Finset I' → Prop}
    {M₀ : Finset I → Prop} {M₁ : Finset I' → Prop}

lemma build_rules (hl : 4 ≤ l)
    (sz : Fintype.card I ≤ l*r) (words : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (p : Profile J U D w φ l) (good : Sound U w φ M₀ A g)
    (detour : ∀ X Y, A X → A Y → Seen U w (X ∩ Y) → φ (X ∩ Y) ≤ 2 →
      Broken J U D w l X Y ∨ Broken J U D w l Y X) :
    Rules J U D w l r A := by
  refine ⟨sz,words,?_,?_⟩
  · intro X a
    obtain ⟨i,u,v,_⟩ := good _ a
    exact ⟨_,u,(p.max _ i).trans (by omega),v,p.ban _ i (by omega)⟩
  intro X Y a b
  by_cases h : Seen U w (X ∩ Y)
  case neg =>
    exact .inl ⟨3,le_rfl,by omega,fun x hx y hy ne s => (h ⟨x,hx,y,hy,ne,s⟩).elim⟩
  by_cases low : φ (X ∩ Y) ≤ 2
  · exact .inr (detour _ _ a b h low)
  exact .inl ⟨_,by omega,(p.max _ h).trans (by omega),p.ban _ h (by omega)⟩

namespace Frame
variable (P : Frame J U D w φ U' D' w' φ')
include P

lemma profile (old : Profile J U D w φ l)
    (mx : ∀ L, Seen U' w' L → P.meet L → φ' L ≤ l-2) :
    Profile J U' D' w' φ' l := by
  refine ⟨?_,fun _ _ => P.ban,fun _ _ => P.turn old⟩
  intro L i
  by_cases e : P.meet L
  · exact mx _ i e
  rw [P.dec _ i e]
  exact (Nat.sub_le _ _).trans (old.max _ (P.seen_up i e))

theorem detour (rg : g=0 ∨ Range l g) (size : g+2*(h+1)+2 ≤ l)
    (old : Profile J U D w φ l) (o : Lengths U w φ M₀ g h l) (v : Lengths U' w' φ' M₁ g (h+1) l)
    (good : Sound U' w' φ' M₁ A' g)
    (stay : ∀ L, Seen U' w' L → ¬P.meet L → (M₁ L ↔ M₀ (P.proj L)))
    (prev : ∀ L, A' L → P.proj L ≠ univ → P.meet L →
      φ (P.proj L)%2=1 ∧ (g=0 → M₀ (P.proj L) → 7 ≤ φ (P.proj L)))
    (i : A' L) (j : A' M) (s : Seen U' w' (L ∩ M)) (small : φ' (L ∩ M) ≤ 2) :
    Broken J U' D' w' l L M ∨ Broken J U' D' w' l M L := by
  have a := good _ i
  have b := good _ j
  have d : ¬P.meet (L ∩ M) := fun e => by
    have := P.dom _ _ s a.1 inter_subset_left e
    omega
  have hL := P.projection rg size o v good stay prev i s inter_subset_left d small
  have hM := P.projection rg size o v good stay prev j s inter_subset_right d small
  have sp := P.dec _ s d
  have neq : P.proj (L ∩ M) ≠ univ := fun t => d (P.full s t)
  rw [P.inter] at neq sp
  have x : P.proj L ≠ univ := by
    intro eq
    rw [eq,univ_inter] at neq sp
    have := hM neq
    omega
  have y : P.proj M ≠ univ := by
    intro eq
    rw [eq,inter_univ] at sp
    have := hL x
    omega
  exact P.broken old a.1 b.1 s d small x y (hL x).1 (hM y).1 (hL x).2 (hM y).2
end Frame
end LooseRamsey.Cyc
