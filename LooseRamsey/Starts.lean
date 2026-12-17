module

public import LooseRamsey.Missing
public import LooseRamsey.ReduceCycle

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# How to choose the start of each step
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

variable {u : V} {R W Q : Finset V} {τ : Finset V → ℕ}

/-- The constraints on a matched pair. At length four we use t=1
and never require the transversal for length one. -/
def Need (l t j : ℕ) := 2 ≤ j ∧ (j=t ∨ (l%2=1 ∧ j+t < l))
def Fits (l t : ℕ) := 0 < t ∧ t+2 ≤ l ∧ l ≤ t+1+l/2 ∧ (l%2=0 → t%2=1)
def Guard (J : Family V) (P : Finset V) (x : V) (l t : ℕ) (F : Finset V) :=
  Disjoint P F ∧ x ∉ F ∧ ∀ j, Need l t j → ∀ S, Disjoint S F →
    (∀ u ∈ P, Route J u x j S) → False

/-- Terminal choices within a step. The same terminal may be used
twice if there is a two-edge route to it inside the step. -/
structure EndsAt (J : Family V) (r l t : ℕ) (u : V) (e : Finset V) (x y z : V) : Prop where
  left : x ∈ e ∧ x ≠ u
  right : y ∈ e ∧ y ≠ u
  either : x ≠ y ∨ ∃ S ⊆ e, Route J u x 2 S
  pair : 0 < t → Fits l t ∧ z ∈ e ∧ z ≠ u ∧ {u,z} ∈ J ∧
    ∀ a ∈ ({x,y} : Finset V), a ≠ z ∧ ∀ j, Need l t j → ¬Reach J r l {u,z} a j

def Repeat (J : Family V) (t : ℕ) (x y z v : V) :=
  v ≠ x ∧ v ≠ y ∧ (t=0 → {x,v} ∈ J ∧ {y,v} ∈ J) ∧ (0 < t → v=z)

def Options (J : Family V) (r l t : ℕ) (u : V) (e R : Finset V) :=
  ∃ x y z, EndsAt J r l t u e x y z ∧ ∀ v ∈ R, v ∈ e → Repeat J t x y z v

def Choose (J : Family V) (r l t : ℕ) (u : V) (e : Finset V) :=
  u ∈ e ∧ t ≤ l ∧ (0 < t → 4 ≤ e.card) ∧
    ∀ R : Finset V, u ∉ R → (∀ v ∈ R, v ∈ e → {u,v} ∈ J) →
      (t = 0 → ∀ v ∈ R, v ∈ e → ∀ w ∈ R, w ∈ e → v ≠ w →
        5 > e.card ∧ ¬(e = {u,v,w} ∧ {v,w} ∈ J)) →
      Options J r l t u e R

lemma two_pairs (p : {u,z} ∈ J) (q : {x,z} ∈ J) (a : u ≠ z) (d : x ≠ z) (k : x ≠ u) :
    Route J u x 2 ({u,z} ∪ {x,z}) := by
  refine (Route.one p (by simp) (by simp) a).snoc q (by simp) (by simp) d.symm ?_
  intro v i j
  simp only [mem_insert,mem_singleton] at i j
  grind

lemma using_pairs (u₁ : u ∈ e) (x₁ : x ∈ e) (xu : x ≠ u)
    (m : ∃ z ∈ e, z ≠ u ∧ z ≠ x ∧ {u,z} ∈ J ∧ {x,z} ∈ J)
    (p : ∀ v ∈ R, v ∈ e → v ≠ x ∧ {x,v} ∈ J) : Options J r l 0 u e R := by
  obtain ⟨z,a,d,f,h,k⟩ := m
  refine ⟨x,x,z,⟨⟨x₁,xu⟩,⟨x₁,xu⟩,.inr ⟨_,?_,two_pairs h k d.symm f.symm xu⟩,by simp⟩,?_⟩
  · exact union_subset (insert_subset u₁ (singleton_subset_iff.mpr a))
      (insert_subset x₁ (singleton_subset_iff.mpr a))
  intro v i j
  obtain ⟨u,m⟩ := p _ i j
  exact ⟨u,u,fun _ => ⟨m,m⟩,by simp⟩

def Link (J : Family V) (u v : V) := u ≠ v ∧ {u,v} ∈ J
lemma Link.swap (p : Link J u v) : Link J v u := ⟨p.1.symm,by rw [pair_comm];exact p.2⟩

lemma order_pairs (hl : 4 ≤ l) (mo : Model H J r l)
    (p : {u,z} ∈ J) (q : {x,y} ∈ J) (d : Disjoint ({u,z} : Finset V) {x,y}) :
    ∃ t, Fits l t ∧ ((∀ j, Need l t j → Miss J r l {u,z} {x,y} j) ∨
      (∀ j, Need l t j → Miss J r l {x,y} {u,z} j)) := by
  by_cases h : l = 4
  · subst l
    exact ⟨1,by unfold Fits;omega,.inl (by unfold Need;omega)⟩
  have a (P Q : Finset V) (t) (c : Choice J r l P Q t) :
      Fits l t ∧ ∀ j, Need l t j → Miss J r l P Q j := by
    obtain ⟨lo,m,n,z,k,f⟩ := c
    exact ⟨⟨by omega,m,n,k⟩,fun j v => v.2.elim (fun e => e.symm ▸ z)
      (fun d => f d.1 j v.1 d.2)⟩
  obtain ⟨t,c|c⟩ := missing (by omega) mo.avoid mo.size d (mo.size _ p) (mo.size _ q)
  · exact ⟨_,(a _ _ _ c).1,.inl (a _ _ _ c).2⟩
  exact ⟨_,(a _ _ _ c).1,.inr (a _ _ _ c).2⟩

lemma matched_start (p : Link J u z) (q : Link J x y)
    (hu : u ∈ e) (hz : z ∈ e) (hx : x ∈ e) (hy : y ∈ e)
    (d : Disjoint ({u,z} : Finset V) {x,y})
    (one : ∀ v ∈ e, Link J u v → v=z) (fit : Fits l t)
    (miss : ∀ j, Need l t j → Miss J r l {u,z} {x,y} j) : Choose J r l t u e := by
  have a (v) (m : v ∈ ({x,y} : Finset V)) : v ≠ u ∧ v ≠ z :=
    ⟨fun e => disjoint_left.mp d (by simp [e]) m,fun e => disjoint_left.mp d (by simp [e]) m⟩
  have k := a x (by simp)
  have w := a y (by simp)
  refine ⟨hu,by have := fit.2.1;omega,?_,?_⟩
  · intro _
    have s : ({u,z} : Finset V) ∪ {x,y} ⊆ e := union_subset
      (insert_subset hu (singleton_subset_iff.mpr hz)) (insert_subset hx (singleton_subset_iff.mpr hy))
    have b := card_le_card s
    rw [card_union_of_disjoint d,card_pair p.1,card_pair q.1] at b
    exact b
  intro R n good _
  refine ⟨x,y,z,⟨⟨hx,k.1⟩,⟨hy,w.1⟩,.inl q.1,fun _ =>
    ⟨fit,hz,p.1.symm,p.2,fun v m => ⟨(a _ m).2,fun j b => miss j b v m⟩⟩⟩,?_⟩
  intro v m j
  have eq := one _ j ⟨fun h => n (h.symm ▸ m),good _ m j⟩
  subst v
  exact ⟨k.2.symm,w.2.symm,by have := fit.1;omega,fun _ => rfl⟩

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

variable {u : V} {R W Q : Finset V} {τ : Finset V → ℕ}

lemma spare (size : 3 ≤ e.card) (a b : V) : ∃ x ∈ e, x ≠ a ∧ x ≠ b := by
  by_contra! none
  have s : e ⊆ {a,b} := by
    intro v h
    by_cases t : v = a
    · simp [t]
    simp [none v h t]
  have := (card_le_card s).trans (card_insert_le _ _)
  simp only [card_singleton] at this
  omega

lemma start_matching (mo : Model H J r l) (hl : 4 ≤ l) (size : 3 ≤ e.card)
    (some : ∀ u ∈ e, ∃ v ∈ e, Link J u v)
    (one : ∀ u ∈ e, ∀ z ∈ e, Link J u z → ∀ x ∈ e, Link J u x → x=z) :
    ∃ u t, Choose J r l t u e := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨z,hz,p⟩ := some u hu
  obtain ⟨x,hx,xu,xz⟩ := spare size u z
  obtain ⟨y,hy,q⟩ := some x hx
  have yu : y ≠ u := fun i => xz (one _ hu _ hz p _ hx (i ▸ q.swap))
  have yz : y ≠ z := fun i => xu (one _ hz _ hu p.swap _ hx (i ▸ q.swap))
  have d : Disjoint ({u,z} : Finset V) {x,y} := by
    rw [disjoint_left]
    simp only [mem_insert,mem_singleton];grind
  obtain ⟨t,a,b|b⟩ := order_pairs hl mo p.2 q.2 d
  · exact ⟨_,_,matched_start p q hu hz hx hy d (one _ hu _ hz p) a b⟩
  exact ⟨_,_,matched_start q p hx hy hu hz d.symm (one _ hx _ hy q) a b⟩

lemma triangle_eq (mo : Model H J r l) (he : e ∈ H) (hu : u ∈ e) (hv : v ∈ e) (hw : z ∈ e)
    (p : Link J u v) (q : Link J u z) (m : Link J v z) : e = {u,v,z} := by
  apply mo.tri _ he _ (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw)))
  · exact (card_eq_three.mpr ⟨u,v,z,p.1,q.1,m.1,rfl⟩).ge
  intro x i y j d
  have := p.2;have := q.2;have := m.2
  have a := p.swap.2;have c := q.swap.2;have k := m.swap.2
  simp only [mem_insert,mem_singleton] at i j
  grind

lemma atMostFour (lo : 5 > e.card) (hu : u ∈ e) (hv : v ∈ e) (hz : z ∈ e)
    (hx : x ∈ e) (hy : y ∈ e) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z)
    (xu : x ≠ u) (xv : x ≠ v) (xz : x ≠ z) (yu : y ≠ u) (yv : y ≠ v) (yz : y ≠ z) :
    y=x := by
  by_contra n
  have s : ({y,x,u,v,z} : Finset V) ⊆ e :=
    insert_subset hy (insert_subset hx (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hz))))
  have a := card_le_card s
  simp [yu,yv,yz,n,xu,xv,xz,uv,uz,vz,card_insert_of_notMem] at a
  omega

lemma several (mo : Model H J r l) (he : e ∈ H) (hu : u ∈ e)
    (s : ∃ v ∈ e, Link J u v)
    (ext : ∀ v ∈ e, Link J u v → ∃ x ∈ e, x ≠ u ∧ Link J x v) :
    Choose J r l 0 u e := by
  refine ⟨hu,by omega,by omega,?_⟩
  intro R out heavy few
  obtain ⟨v,hv,p,t⟩ : ∃ v ∈ e, Link J u v ∧ ((∃ w ∈ R, w ∈ e) → v ∈ R) := by
    by_cases h : ∃ w ∈ R, w ∈ e
    · obtain ⟨v,i,j⟩ := h
      exact ⟨v,j,⟨fun d => out (d.symm ▸ i),heavy v i j⟩,fun _ => i⟩
    obtain ⟨v,i,j⟩ := s
    exact ⟨v,i,j,fun f => (h f).elim⟩
  obtain ⟨x,hx,xu,k⟩ := ext v hv p
  refine using_pairs hu hx xu ⟨v,hv,p.1.symm,k.1.symm,p.2,k.2⟩ ?_
  intro z i j
  by_cases n : v=z
  · subst z;exact ⟨k.swap.1,k.2⟩
  have q : Link J u z := ⟨fun d => out (d.symm ▸ i),heavy z i j⟩
  obtain ⟨lo,m⟩ := few rfl _ (t ⟨z,i,j⟩) hv _ i j n
  have no : ¬ Link J v z := fun a => m ⟨triangle_eq mo he hu hv j p q a,a.2⟩
  obtain ⟨y,hy,yu,b⟩ := ext z j q
  have xz : x ≠ z := fun d => no (d ▸ k.swap)
  have yv : y ≠ v := fun d => no (d ▸ b)
  have eq := atMostFour lo hu hv j hx hy p.1 q.1 n xu k.1 xz yu yv b.1
  exact ⟨xz.symm,eq ▸ b.2⟩

theorem starts (mo : Model H J r l) (hl : 4 ≤ l) (he : e ∈ H) :
    ∃ u t, Choose J r l t u e := by
  have sz := (mo.rank _ he).1
  by_cases s : ∀ u ∈ e, ∃ v ∈ e, Link J u v
  case neg =>
    push Not at s
    obtain ⟨u,hu,n⟩ := s
    obtain ⟨x,hx,xu,_⟩ := spare sz u u
    obtain ⟨y,hy,yu,yx⟩ := spare sz u x
    exact ⟨u,0,hu,by omega,by omega,fun R d p _ =>
      ⟨x,y,u,⟨⟨hx,xu⟩,⟨hy,yu⟩,.inl yx.symm,by simp⟩,
        fun v i j => (n v j ⟨fun a => d (a.symm ▸ i),p _ i j⟩).elim⟩⟩
  by_cases h : ∀ u ∈ e, ∀ z ∈ e, Link J u z → ∀ x ∈ e, Link J u x → x=z
  · exact start_matching mo hl sz s h
  push Not at h
  obtain ⟨u,hu,z,hz,p,x,hx,q,d⟩ := h
  by_cases a : ∀ v ∈ e, Link J u v → ∃ y ∈ e, y ≠ u ∧ Link J y v
  · exact ⟨_,_,several mo he hu (s _ hu) a⟩
  push Not at a
  obtain ⟨v,hv,k,b⟩ := a
  refine ⟨v,0,several mo he hv (s _ hv) ?_⟩
  intro y hy m
  have eq : y=u := Classical.byContradiction fun n => b _ hy n m.swap
  subst y
  by_cases xv : x = v
  · exact ⟨z,hz,by grind,p.swap⟩
  exact ⟨x,hx,xv,q.swap⟩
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

variable {u : V} {R W Q : Finset V} {τ : Finset V → ℕ}

/-- A loose path in the graph on the neighbours closes through u.
The coarser bound l*r on the degree suffices. -/
lemma low_degree (mo : Model H J r l) (hl : 4 ≤ l) (ne : R.Nonempty)
    (adj : ∀ x ∈ R, Link J x u) :
    ∃ x ∈ R, (R.filter fun y => Link J x y).card ≤ l*r := by
  by_contra! high
  have go (x) (hx : x ∈ R) (S : Finset V) (sz : S.card ≤ l*r) :
      ∃ y ∈ R, Link J x y ∧ y ∉ S := by
    by_contra! no
    have sub : R.filter (fun y => Link J x y) ⊆ S :=
      fun _ a => no _ (mem_filter.mp a).1 (mem_filter.mp a).2
    exact (high x hx).not_ge ((card_le_card sub).trans sz)
  have walk (n) (hn : 1 ≤ n) (hi : n ≤ l) :
      ∃ x y S, S ⊆ R ∧ Route J x y n S := by
    induction n with
    | zero => omega
    | succ i ih =>
      by_cases h : i=0
      · subst i
        obtain ⟨x,hx⟩ := ne
        obtain ⟨y,hy,k,_⟩ := go x hx ∅ (by simp)
        exact ⟨x,y,{x,y},insert_subset hx (singleton_subset_iff.mpr hy),
          Route.one k.2 (by simp) (by simp) k.1⟩
      obtain ⟨x,y,S,a,p⟩ := ih (by omega) (by omega)
      obtain ⟨z,hz,q,o⟩ := go _ (a p.dst) S
        ((p.size mo.size).trans (Nat.mul_le_mul_right _ (by omega)))
      refine ⟨x,z,_,union_subset a (insert_subset (a p.dst) (singleton_subset_iff.mpr hz)),
        p.snoc q.2 (by simp) (by simp) q.1 ?_⟩
      intro v i j
      exact (mem_insert.mp j).resolve_right (fun t => o ((mem_singleton.mp t) ▸ i))
  obtain ⟨x,y,S,a,p⟩ := walk (l-2) (by omega) (by omega)
  have b := adj _ (a p.src)
  have c := adj _ (a p.dst)
  refine mo.avoid.two p (two_pairs b.2 c.2 b.1 c.1 p.ne.symm) (by omega) le_rfl (by omega) ?_
  intro i j t
  have k := (adj _ (a j)).1
  simpa [mem_union,k,or_comm] using t

def triads (J : Family V) (u : V) (R : Finset V) : Family V :=
  R.biUnion fun x => (R.filter fun y => Link J x y).image fun y => {u,x,y}

lemma triangles (mo : Model H J r l) (hl : 4 ≤ l) (adj : ∀ x ∈ R, Link J x u) :
    (triads J u R).card ≤ R.card*(l*r) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases n : R.Nonempty
    case neg => simp [triads,not_nonempty_iff_eq_empty.mp n]
    obtain ⟨x,hx,sm⟩ := low_degree mo hl n adj
    have h := ih (R.erase x) (erase_ssubset hx) fun _ m => adj _ (mem_of_mem_erase m)
    have s : triads J u R ⊆ triads J u (R.erase x) ∪
        ((R.filter fun y => Link J x y).image fun y => ({u,x,y} : Finset V)) := by
      intro e m
      obtain ⟨v,hv,a⟩ := mem_biUnion.mp m
      obtain ⟨z,hz,rfl⟩ := mem_image.mp a
      obtain ⟨i,j⟩ := mem_filter.mp hz
      by_cases d : v=x
      · subst v;exact mem_union_right _ (mem_image.mpr ⟨_,hz,rfl⟩)
      by_cases f : z=x
      · subst z;exact mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,j.swap⟩,
          by rw [pair_comm x v]⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨d,hv⟩,
        mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨f,i⟩,j⟩,rfl⟩⟩)
    apply (card_le_card s).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add h (card_image_le.trans sm)).trans
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one hx]
end LooseRamsey.Cyc
