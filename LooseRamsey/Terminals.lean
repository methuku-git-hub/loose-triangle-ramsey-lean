module

public import LooseRamsey.Sunflowers

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# The number of distinct available terminals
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

/-- A family of steps with one start per step. -/
structure Steps (J : Family V) (U D : Finset V) (E : Family V)
    (f : Finset V → V) (r B : ℕ) : Prop where
  sub : E ⊆ J
  size : ∀ e ∈ E, e.card ≤ r
  dis : ∀ e ∈ E, Disjoint e D
  src : ∀ e ∈ E, f e ∈ e
  inside : ∀ e ∈ E, f e ∈ U
  only : ∀ e ∈ E, Only e U (f e)
  unique : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → f e ≠ f e' → ∀ z ∈ e, z ∈ e' → Only e e' z
  cap : ∀ u, ∀ z ∉ U, (E.filter fun e => f e = u ∧ z ∈ e).card ≤ B

def Bunch (f : Finset V → V) (w : V → I → ℕ) (z : V) (X : Finset I) (G : Family V) :=
  (∀ e ∈ G, z ∈ e) ∧ ∀ e ∈ G, ∀ h ∈ G, e ≠ h → f e ≠ f h ∧ ties w (f e) (f h) = X

def SomeBunch (U : Finset V) (f : Finset V → V) (w : V → I → ℕ) (X : Finset I) (G : Family V) :=
  ∃ z ∉ U, Bunch f w z X G

lemma Steps.shrink (h : Steps J U D E f r B) (s : F ⊆ E) : Steps J U D F f r B :=
  ⟨s.trans h.sub,fun _ a => h.size _ (s a),fun _ a => h.dis _ (s a),
    fun _ a => h.src _ (s a),fun _ a => h.inside _ (s a),fun _ a => h.only _ (s a),
    fun _ a _ b => h.unique _ (s a) _ (s b),fun u z o =>
      (card_le_card (filter_subset_filter _ s)).trans (h.cap u z o)⟩

lemma Steps.fresh (h : Steps J U D E f r B) (x : V)
    (deg : Z.card*B < (E.filter fun e => f e = x).card) :
    ∃ e ∈ E, f e = x ∧ Only e Z x := by
  by_contra! bad
  have cov := byCover (E.filter fun e => f e = x) (Z \ U)
    (fun z => E.filter fun e => f e = x ∧ z ∈ e) B (by
      intro e he
      obtain ⟨m,n⟩ := mem_filter.mp he
      have a := bad _ m n
      unfold Only at a
      push Not at a
      obtain ⟨z,y,w,q⟩ := a
      exact ⟨z,mem_sdiff.mpr ⟨w,fun s => q ((h.only _ m z y s).trans n)⟩,
        mem_filter.mpr ⟨m,n,y⟩⟩) (fun z hz => h.cap _ _ (mem_sdiff.mp hz).2)
  exact deg.not_ge (cov.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)))

lemma Bunch.few (p : Bunch f w z X G) (v : V) :
    (G.filter fun e => ¬ties w (f e) v ⊆ X).card ≤ Fintype.card I := by
  let C := fun i => G.filter fun e => i ∉ X ∧ w (f e) i = w v i
  rw [←card_univ,←Nat.mul_one (univ : Finset I).card]
  refine byCover _ _ C 1 ?_ ?_
  · intro e h
    obtain ⟨a,k⟩ := mem_filter.mp h
    obtain ⟨i,m,n⟩ := not_subset.mp k
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨a,n,(mem_filter.mp m).2⟩⟩
  intro i _
  apply card_le_one.mpr
  intro e m g t
  obtain ⟨a,o,b⟩ := mem_filter.mp m
  obtain ⟨c,_,q⟩ := mem_filter.mp t
  by_contra ne
  apply o
  rw [←(p.2 e a g c ne).2]
  exact mem_filter.mpr ⟨mem_univ _,b.trans q.symm⟩

lemma Steps.other (h : Steps J U D E f r B) (s : G ⊆ E) (p : Bunch f w z X G)
    (_m : e ∈ G) (Z : Finset V) (x y : V)
    (large : 1+Z.card+2*Fintype.card I < G.card) :
    ∃ a ∈ G, e ≠ a ∧ Only a Z z ∧ ties w (f a) x ⊆ X ∧ ties w (f a) y ⊆ X := by
  let T := G.filter fun a => ¬Only a Z z
  have small : T.card ≤ Z.card := by
    have cov := byCover T (Z.erase z) (fun i => G.filter fun a => i ∈ a) 1 (by
      intro a ha
      obtain ⟨l,b⟩ := mem_filter.mp ha
      unfold Only at b
      push Not at b
      obtain ⟨i,u,v,d⟩ := b
      exact ⟨i,mem_erase.mpr ⟨d,v⟩,mem_filter.mpr ⟨l,u⟩⟩) (by
      intro i hi
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ra,sa⟩ := mem_filter.mp ha
      obtain ⟨rb,sb⟩ := mem_filter.mp hb
      by_contra n
      exact (mem_erase.mp hi).1 (h.unique _ (s ra) _ (s rb) n (p.2 _ ra _ rb n).1
        z (p.1 _ ra) (p.1 _ rb) i sa sb))
    rw [Nat.mul_one] at cov
    exact cov.trans (card_le_card (erase_subset _ _))
  let A := fun v => G.filter fun a => ¬ties w (f a) v ⊆ X
  by_contra! bad
  have c : G ⊆ insert e (T ∪ A x ∪ A y) := by
    intro a ha
    by_cases n : e = a
    · exact mem_insert.mpr (.inl n.symm)
    by_cases b : Only a Z z
    case neg => exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,b⟩)))
    by_cases k : ties w (f a) x ⊆ X
    case neg => exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,k⟩)))
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha,bad _ ha n b k⟩))
  have a := (card_le_card c).trans (card_insert_le _ _)
  have j := card_union_le T (A x)
  have i := card_union_le (T ∪ A x) (A y)
  have b : (A x).card ≤ Fintype.card I := p.few x
  have k : (A y).card ≤ Fintype.card I := p.few y
  omega

end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

def threshold (l r : ℕ) := 200*(l*r+1)

lemma ties_comm (w : V → I → ℕ) (x y : V) : ties w x y = ties w y x := by
  ext i
  simp [ties,eq_comm]

lemma transfer_ties (a : ties w x y = X) (b : ties w x z ⊆ X) :
    ties w x z = X ∩ ties w y z := by
  apply Subset.antisymm
  · intro i t
    have e := b t
    refine mem_inter.mpr ⟨e,?_⟩
    rw [←a] at e
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.symm.trans (mem_filter.mp t).2⟩
  intro i t
  obtain ⟨s,u⟩ := mem_inter.mp t
  rw [←a] at s
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp s).2.trans (mem_filter.mp u).2⟩

/-- A pruned family can be traversed in pairs of steps through a common
outside vertex. -/
structure Fan (J : Family V) (U D : Finset V) (E : Family V) (f : Finset V → V)
    (w : V → I → ℕ) (X : Finset I) (l r B : ℕ) : Prop where
  steps : Steps J U D E f r B
  order : Fintype.card I ≤ l*r
  many : ∀ e ∈ E, threshold l r*B < (cluster E f e).card
  grp : ∀ e ∈ E, Rich (SomeBunch U f w X) (threshold l r/2) E e

variable (P : Fan J U D E f w X l r B)
include P

lemma Fan.first (h : x ∈ E.image f) (sz : Z.card ≤ 2*(l*r)) :
    ∃ e ∈ E, f e = x ∧ Only e Z x := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  exact P.steps.fresh _ ((Nat.mul_le_mul_right B (show Z.card ≤ threshold l r by
    unfold threshold;omega)).trans_lt (P.many a m))

lemma Fan.second (he : e ∈ E) (sz : Z.card ≤ 2*(l*r))
    (x y : V) :
    ∃ z ∉ U, ∃ a ∈ E, z ∈ e ∧ z ∈ a ∧ Only e a z ∧ Only a Z z ∧
      ties w (f a) (f e) = X ∧ ties w (f a) x = X ∩ ties w (f e) x ∧
      ties w (f a) y = X ∩ ties w (f e) y := by
  obtain ⟨G,sub,m,k,z,out,g⟩ := P.grp e he
  obtain ⟨a,ha,ne,one,u,v⟩ := P.steps.other sub g m Z x y (by
    have := P.order;unfold threshold at k;omega)
  have t := (g.2 a ha e m ne.symm).2
  exact ⟨z,out,a,sub ha,g.1 _ m,g.1 _ ha,
    P.steps.unique e he a (sub ha) ne (g.2 _ m _ ha ne).1 _ (g.1 _ m) (g.1 _ ha),
    one,t,transfer_ties t u,transfer_ties t v⟩

lemma Fan.pair (h : x ∈ E.image f) (sz : Z.card ≤ 2*(l*r)) (a b : V) :
    ∃ y ∈ E.image f, ∃ T, Route J x y 2 T ∧ Only T Z x ∧ Disjoint T D ∧
      ties w y x = X ∧ ties w y a = X ∩ ties w x a ∧ ties w y b = X ∩ ties w x b := by
  obtain ⟨e,he,rfl,u⟩ := P.first h sz
  obtain ⟨z,o,t,ht,z₁,z₂,m,s,i,j,k⟩ := P.second he sz a b
  have xz : f e ≠ z := fun eq => o (eq ▸ P.steps.inside _ he)
  have yz : z ≠ f t := fun eq => o (eq.symm ▸ P.steps.inside _ ht)
  refine ⟨f t,mem_image_of_mem _ ht,e ∪ t,
    (Route.one (P.steps.sub he) (P.steps.src _ he) z₁ xz).snoc
    (P.steps.sub ht) z₂ (P.steps.src _ ht) yz m,?_,
    disjoint_union_left.mpr ⟨P.steps.dis e he,P.steps.dis t ht⟩,i,j,k⟩
  intro v hv h
  rcases mem_union.mp hv with a|b
  · exact u _ a h
  have eq := s _ b h
  exact u v (eq.symm ▸ z₁) h

/-- Extend an existing path by any even number of steps, retaining
exactly the agreements inside X with two fixed words. -/
lemma Fan.extend (rank : ∀ e ∈ J, e.card ≤ r)
    (p : Route J x y n S) (dy : y ∈ E.image f) (dis : Disjoint S D)
    (z : V) (u : ties w y x ⊆ X) (v : ties w y z ⊆ X)
    (t : ℕ) (lt : n+2*t ≤ l) :
    ∃ a ∈ E.image f, ∃ T, Route J x a (n+2*t) T ∧ Disjoint T D ∧
      ties w a x = ties w y x ∧ ties w a z = ties w y z := by
  induction t with
  | zero => exact ⟨y,dy,S,p,dis,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨a,ha,T,p,d,eq,g⟩ := ih (by omega)
    obtain ⟨b,hb,R,q,one,e,_,s,h⟩ := P.pair ha (Z:=T)
      ((p.size rank).trans ((Nat.mul_le_mul_right r (by omega : n+2*t ≤ l)).trans (by omega))) x z
    rw [eq,inter_eq_right.mpr u] at s
    rw [g,inter_eq_right.mpr v] at h
    rw [show n+2*(t+1)=n+2*t+2 by omega]
    exact ⟨b,hb,_,p.join q one.flip,disjoint_union_left.mpr ⟨d,e⟩,s,h⟩

lemma Fan.even (rank : ∀ e ∈ J, e.card ≤ r) (h : x ∈ E.image f)
    (len : 2 ≤ n) (le : n ≤ l) (ev : n%2=0) :
    ∃ a ∈ E.image f, ∃ T, Route J x a n T ∧ Disjoint T D ∧ ties w a x = X := by
  obtain ⟨y,hy,T,p,_,d,z,_⟩ := P.pair h (Z:=∅) (by simp) x x
  obtain ⟨a,m,R,q,e,c,_⟩ := P.extend rank p hy d x z.le z.le (n/2-1) (by omega)
  rw [show 2+2*(n/2-1)=n by omega] at q
  exact ⟨a,m,R,q,e,c.trans z⟩
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {t u : Finset V → V}

def AtTip (E : Family V) (U : Finset V) (f t : Finset V → V) (w : V → I → ℕ)
    (X : Finset I) (l r : ℕ) :=
  ∀ e ∈ E, t e ∉ U ∧ Rich (Bunch f w (t e) X) (threshold l r) E e

lemma AtTip.fan (h : AtTip E U f t w X l r) (p : Steps J U D E f r B)
    (n : Fintype.card I ≤ l*r) (m : ∀ e ∈ E, threshold l r*B < (cluster E f e).card) :
    Fan J U D E f w X l r B := by
  refine ⟨p,n,m,?_⟩
  intro e he
  obtain ⟨a,G,s,v,c,d⟩ := h e he
  exact ⟨G,s,v,(Nat.div_le_self _ _).trans c,t e,a,d⟩

lemma AtTip.next (p : AtTip E U f t w X l r) (h : Steps J U D E f r B)
    (n : Fintype.card I ≤ l*r) (m : e ∈ E) (sz : Z.card ≤ l*r) (x : V) :
    ∃ a ∈ E, t e ∈ e ∧ t e ∈ a ∧ f a ≠ t e ∧ Only e a (t e) ∧ Only a Z (t e) ∧
      ties w (f a) (f e) = X ∧ ties w (f a) x = X ∩ ties w (f e) x := by
  obtain ⟨o,G,s,v,c,d⟩ := p e m
  obtain ⟨a,ha,ne,u,b,_⟩ := h.other s d v Z x x (by unfold threshold at c;omega)
  have q := d.2 _ v _ ha ne
  have p' := (d.2 _ ha _ v ne.symm).2
  exact ⟨a,s ha,d.1 _ v,d.1 _ ha,fun eq => o (eq ▸ h.inside _ (s ha)),
    h.unique _ m _ (s ha) ne q.1 _ (d.1 _ v) (d.1 _ ha),u,p',transfer_ties p' b⟩

variable (P : Fan J U D E f w X l r B)
include P

lemma Fan.more (rank : ∀ e ∈ J, e.card ≤ r)
    (p : Route J x y m S) (dy : y ∈ E.image f) (dis : Disjoint S D)
    (q : ties w y x = Y) (sub : Y ⊆ X)
    (size : m ≤ n) (le : n ≤ l) (ev : n%2=m%2) :
    ∃ z ∈ E.image f, ∃ T, Route J x z n T ∧ Disjoint T D ∧ ties w z x = Y := by
  obtain ⟨a,m',R,p',d,c,_⟩ := P.extend rank p dy dis x (q.le.trans sub) (q.le.trans sub)
    ((n-m)/2) (by omega)
  rw [show m+2*((n-m)/2)=n by omega] at p'
  exact ⟨a,m',R,p',d,c.trans q⟩

lemma Fan.odd (rank : ∀ e ∈ J, e.card ≤ r) (tip : AtTip E U f t w X l r)
    (he : e ∈ E) (short : ∃ S ⊆ e, Route J (f e) (t e) 2 S)
    (lo : 3 ≤ n) (hi : n ≤ l) (od : n%2=1) :
    ∃ z ∈ E.image f, ∃ T, Route J (f e) z n T ∧ Disjoint T D ∧ ties w z (f e) = X := by
  obtain ⟨S,s,p⟩ := short
  obtain ⟨a,ha,_,m,k,q,_,j,_⟩ := tip.next P.steps P.order he (Z:=∅) (by simp) (f e)
  have z := p.snoc (P.steps.sub ha) m (P.steps.src _ ha) k.symm (q.sub s Subset.rfl)
  exact P.more rank z (mem_image_of_mem _ ha)
    (disjoint_union_left.mpr ⟨Disjoint.mono_left s (P.steps.dis e he),P.steps.dis a ha⟩) j
    Subset.rfl lo hi od

lemma Fan.cross (Q : Fan J U D E f w Y l r B)
    (rank : ∀ e ∈ J, e.card ≤ r) (p : AtTip E U f t w X l r) (q : AtTip E U f u w Y l r)
    (he : e ∈ E) (diff : t e ≠ u e)
    (lo : 3 ≤ n) (hi : n ≤ l) :
    ∃ x ∈ E.image f, ∃ z ∈ E.image f, ∃ T, Route J x z n T ∧ Disjoint T D ∧
      ties w z x = X ∩ Y := by
  have h := P.steps
  by_cases ev : n%2 = 0
  · obtain ⟨x,m,S,path,_,d,xi,_⟩ := P.pair (mem_image_of_mem _ he) (Z:=∅) (by simp) (f e) (f e)
    have len := (path.size rank).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ l))
    obtain ⟨z,hz,T,path',one,d',_,u,_⟩ := Q.pair m (Z:=S) (by omega) (f e) (f e)
    rw [xi,inter_comm] at u
    exact ⟨_,mem_image_of_mem _ he,Q.more rank (path.join path' one.flip) hz
      (disjoint_union_left.mpr ⟨d,d'⟩) u inter_subset_right (by omega) hi ev⟩
  obtain ⟨a,ha,te,ta,ne,one,_,i,_⟩ := p.next h P.order he (Z:=∅) (by simp) (f e)
  have sz := (h.size a ha).trans (Nat.le_mul_of_pos_left r (by omega : 0 < l))
  obtain ⟨b,hb,ue,ub,ne',two,k,_,j⟩ := q.next h P.order he (Z:=a) sz (f a)
  rw [ties_comm w (f e) (f a),i,inter_comm] at j
  have route := (Route.one (h.sub ha) (h.src _ ha) ta ne).snoc (h.sub he) te ue diff one.flip
  have v : Only (a ∪ e) b (u e) := fun z hz m => (mem_union.mp hz).elim
    (fun g => k _ m g) (fun g => two _ g m)
  have route' := route.snoc (h.sub hb) ub (h.src _ hb) ne'.symm v
  exact ⟨_,mem_image_of_mem _ ha,Q.more rank route' (mem_image_of_mem _ hb)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h.dis _ ha,h.dis _ he⟩,h.dis _ hb⟩)
    j inter_subset_right lo hi (by omega)⟩
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

/-- Three terminals used in the detour. The two extreme terminals agree
precisely on the intersection of the two cores. -/
def Fork (J : Family V) (U D : Finset V) (w : V → I → ℕ)
    (X Y : Finset I) (n : ℕ) : Prop :=
  ∃ v ∈ U, ∃ x ∈ U, ∃ y ∈ U, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
    ties w v x = X ∧ ties w v y = Y ∧ ties w x y = X ∩ Y ∧
    ∃ S, Route J x y n S ∧ Disjoint S D

lemma Fan.fork (P : Fan J U D E f w X l r B) (Q : Fan J U D E f w Y l r B)
    (rank : ∀ e ∈ J, e.card ≤ r) (ne : E.Nonempty)
    (words : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v)
    (lo : 4 ≤ n) (hi : n ≤ l) (par : n%2=0) :
    Fork J U D w X Y n := by
  obtain ⟨e,he⟩ := ne
  let v := f e
  have hv : v ∈ E.image f := mem_image_of_mem _ he
  have inU (x) (m : x ∈ E.image f) : x ∈ U := by
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    exact P.steps.inside _ h
  obtain ⟨x,hx,T,p,_,d,t,_⟩ := P.pair hv (Z:=∅) (by simp) v v
  obtain ⟨y,hy,S,q,o,d',s,g,_⟩ := Q.pair hv (Z:=T)
    (((p.size rank).trans (Nat.mul_le_mul_right _ (show 2 ≤ l by omega))).trans (by omega)) x v
  rw [ties_comm w v x,t,inter_comm] at g
  have path := p.rev.join q o.flip
  obtain ⟨z,hz,R,u,e,a,b⟩ := Q.extend rank path hy (disjoint_union_left.mpr ⟨d,d'⟩)
    v (g.le.trans inter_subset_right) s.le ((n-4)/2) (by omega)
  rw [show 2+2+2*((n-4)/2)=n by omega] at u
  refine ⟨v,inU _ hv,x,inU _ hx,z,inU _ hz,p.ne,?_,u.ne,?_,?_,?_,R,u,e⟩
  · intro eq
    subst z
    have full := b.symm
    have uniq : y = v := words _ (inU _ hy) _ (inU _ hv) full
    exact q.ne uniq.symm
  · rw [ties_comm];exact t
  · rw [ties_comm];exact b.trans s
  · rw [ties_comm];exact a.trans g
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {B K d : ℕ} {E F G : Family V} {D Z T' e' : Finset V} {f : Finset V → V}
  {I : Type} [Fintype I] [DecidableEq I] {w : V → I → ℕ} {X Y : Finset I}
  {x y z v : V}

variable {t u : Finset V → V} {A : Finset I → Prop}

def Tip (E : Family V) (U : Finset V) (f t : Finset V → V) :=
  (∀ e ∈ E, t e ∈ e ∧ t e ∉ U) ∧
    ∀ e ∈ E, ∀ a ∈ E, e ≠ a → t e = t a → f e ≠ f a

lemma Tip.shrink (h : Tip E U f t) (s : F ⊆ E) : Tip F U f t :=
  ⟨fun _ m => h.1 _ (s m),fun _ m _ n => h.2 _ (s m) _ (s n)⟩

lemma Tip.atTip (h : Tip E U f t) (s : F ⊆ E)
    (g : ∀ e ∈ F, Rich (Uniform (w ∘ f) t X) (threshold l r) F e) :
    AtTip F U f t w X l r := by
  intro e he
  obtain ⟨G,a,b,c,j⟩ := g _ he
  have v (x) (m : x ∈ G) : t x = t e := by
    by_cases u : x = e
    · rw [u]
    exact (j _ m _ b u).1
  refine ⟨(h.1 e (s he)).2,G,a,b,c,?_,?_⟩
  · intro x m
    rw [←v x m]
    exact (h.1 _ (s (a m))).1
  intro x m y n d
  have q := j _ m _ n d
  exact ⟨h.2 _ (s (a m)) _ (s (a n)) d q.1,q.2⟩

def Forbid (J : Family V) (U D : Finset V) (w : V → I → ℕ) (X : Finset I) (a : ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ties w x y = X → Ban J D x y a

def Broken (J : Family V) (U D : Finset V) (w : V → I → ℕ) (l : ℕ) (X Y : Finset I) :=
  ∃ n, 4 ≤ n ∧ n ≤ l ∧ n%2 = 0 ∧ ¬Fork J U D w X Y n

/-- The information about previous paths needed by the distinct-values argument. -/
structure Rules (J : Family V) (U D : Finset V) (w : V → I → ℕ) (l r : ℕ)
    (A : Finset I → Prop) : Prop where
  size : Fintype.card I ≤ l*r
  words : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v
  odd : ∀ X, A X → ∃ a, 3 ≤ a ∧ a ≤ l ∧ a%2 = 1 ∧ Forbid J U D w X a
  mix : ∀ X Y, A X → A Y →
    (∃ a, 3 ≤ a ∧ a ≤ l ∧ Forbid J U D w (X ∩ Y) a) ∨
      Broken J U D w l X Y ∨ Broken J U D w l Y X

def Clean (E : Family V) (U : Finset V) (f : Finset V → V) (w : V → I → ℕ)
    (l r : ℕ) (A : Finset I → Prop) :=
  ∀ X G, G ⊆ E → threshold l r ≤ G.card → SomeBunch U f w X G → A X

lemma Clean.get (h : Clean E U f w l r A) (s : F ⊆ E) (ne : F.Nonempty)
    (P : AtTip F U f t w X l r) : A X := by
  obtain ⟨e,m⟩ := ne
  obtain ⟨out,G,sub,_,sz,a⟩ := P e m
  exact h _ _ (sub.trans s) sz ⟨t e,out,a⟩

lemma Rules.no_fans (c : Rules J U D w l r A) (rank : ∀ e ∈ J, e.card ≤ r)
    (a : A X) (b : A Y) (P : Fan J U D E f w X l r B) (Q : Fan J U D E f w Y l r B)
    (p : AtTip E U f t w X l r) (q : AtTip E U f u w Y l r)
    (he : e ∈ E) (alt : t e ≠ u e ∨ ∃ S ⊆ e, Route J (f e) (t e) 2 S) : False := by
  have inU (x) (m : x ∈ E.image f) : x ∈ U := by
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    exact P.steps.inside _ h
  rcases alt with z|sh
  case inr =>
    obtain ⟨n,lo,hi,od,ban⟩ := c.odd _ a
    obtain ⟨y,m,S,j,d,k⟩ := P.odd rank p he sh lo hi od
    exact ban _ (inU _ m) _ (P.steps.inside e he) j.ne.symm k S j.rev d
  rcases c.mix X Y a b with ⟨n,lo,hi,ban⟩|⟨n,lo,hi,ev,h⟩|⟨n,lo,hi,ev,h⟩
  · obtain ⟨x,s,y,m,S,j,d,k⟩ := P.cross Q rank p q he z lo hi
    exact ban _ (inU _ m) _ (inU _ s) j.ne.symm k S j.rev d
  · exact h (P.fork Q rank ⟨e,he⟩ c.words lo hi ev)
  exact h (Q.fork P rank ⟨e,he⟩ c.words lo hi ev)

theorem distinct_ends (rank : ∀ e ∈ J, e.card ≤ r) (c : Rules J U D w l r A)
    (h : Steps J U D E f r B) (p : Tip E U f t) (q : Tip E U f u)
    (alt : ∀ e ∈ E, t e ≠ u e ∨ ∃ S ⊆ e, Route J (f e) (t e) 2 S)
    (good : Clean E U f w l r A) :
    E.card ≤ 2*(amp (l*r)*(threshold l r*B*(E.image f).card)) +
      2*((E.image t).card*waste (l*r) (threshold l r)+(E.image u).card*waste (l*r) (threshold l r)) := by
  refine enough (w ∘ f) t u E f (threshold l r) _ _ c.size (by unfold threshold;omega) ?_
  intro X Y F s ne d
  have i := p.atTip (w:=w) (X:=X) s (fun e m => (d e m).2.1)
  have j := q.atTip (w:=w) (X:=Y) s (fun e m => (d e m).2.2)
  have l₁ := i.fan (h.shrink s) c.size (fun e m => (d e m).1)
  have l₂ := j.fan (h.shrink s) c.size (fun e m => (d e m).1)
  obtain ⟨e,m⟩ := ne
  exact c.no_fans rank (good.get s ⟨e,m⟩ i) (good.get s ⟨e,m⟩ j) l₁ l₂ i j m (alt e (s m))

end LooseRamsey.Cyc
