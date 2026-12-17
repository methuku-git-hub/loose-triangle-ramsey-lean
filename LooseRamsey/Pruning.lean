module

public import LooseRamsey.History

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Exceptional patterns and the initial layer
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

lemma Past.on_step (p : Past U D path r h) (q : Steps J U D E f r B)
    (a : x ∈ U) (m : e ∈ E) (y) (z : y ∈ path x) (s : y ∈ e) :
    y = x ∧ x = f e := by
  have e₁ : y = x := by
    by_contra n
    exact disjoint_left.mp (q.dis _ m) s (p.inner x a _ z n)
  exact ⟨e₁,q.only _ m x (e₁ ▸ s) a⟩

lemma Track.forced {a : ℕ} (P : Track J U D R₀ w X path r l h b a)
    (past : Past U D path r h) (q : Steps J U D E f r B)
    (s : G ⊆ E) (g : Bunch f w z X G) (o : z ∉ U)
    (k : threshold l r ≤ G.card) (he : e ∈ G) :
    Reach J r l {P.owner (f e),P.mate (f e)} z (P.i+1) := by
  intro Z cost out nz
  let p := fun x => ({P.owner (f x),P.mate (f x)} : Finset V)
  have same (x) (hx : x ∈ G) (y) (hy : y ∈ G) : p x = p y := by
    by_cases n : x = y
    · rw [n]
    have a := g.2 _ hx _ hy n
    have c := P.common _ (q.inside _ (s hx)) _ (q.inside _ (s hy)) a.1 a.2
    unfold p
    rw [c.1,c.2.1]
  let R := fun d => P.leg (f d) ∪ d
  have cov (i) (m : i ∈ Z) : (G.filter fun d => i ∈ R d).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,j⟩ := mem_filter.mp hu
    obtain ⟨c,t⟩ := mem_filter.mp hv
    by_contra ne
    have g' := g.2 u a v c ne
    have u' := q.inside _ (s a)
    have v' := q.inside _ (s c)
    rcases mem_union.mp j with b|b <;> rcases mem_union.mp t with d|d
    · have pi : i ∈ p u := (P.common _ u' _ v' g'.1 g'.2).2.2 i b (P.incl _ v' d)
      rw [same _ a _ he] at pi
      exact disjoint_left.mp out pi m
    · exact g'.1 (past.on_step q u' (s c) i (P.incl _ u' b) d).2
    · exact g'.1.symm (past.on_step q v' (s a) i (P.incl _ v' d) b).2
    have eq := q.unique _ (s a) _ (s c) ne g'.1 _ (g.1 _ a) (g.1 _ c) i b d
    exact nz (eq ▸ m)
  have ex : ∃ d ∈ G, Disjoint (R d) Z := by
    by_contra! no
    have low := byCover G Z (fun i => G.filter fun d => i ∈ R d) 1 (by
      intro d hd
      obtain ⟨i,u,v⟩ := not_disjoint_iff.mp (no _ hd)
      exact ⟨i,v,mem_filter.mpr ⟨hd,u⟩⟩) cov
    rw [Nat.mul_one] at low
    unfold threshold at k
    rw [mul_assoc,mul_comm r] at cost
    omega
  obtain ⟨a,ha,d⟩ := ex
  refine ⟨R a,d,?_⟩
  intro x hx
  change x ∈ p e at hx
  rw [same e he a ha] at hx
  have u := q.inside _ (s ha)
  refine (P.walk _ u x hx).snoc (q.sub (s ha)) (q.src _ (s ha)) (g.1 _ ha)
    (fun eq => o (eq ▸ u)) ?_
  exact fun y m h => (past.on_step q u (s ha) y (P.incl _ u m) h).1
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

def Regular (U : Finset V) (w : V → I → ℕ) (φ : Finset I → ℕ)
    (mark : Finset I → Prop) (g : ℕ) (X : Finset I) :=
  Seen U w X ∧ 3 ≤ φ X ∧ φ X%2=1 ∧ (g=0 → mark X → 7 ≤ φ X)

def smallLoss (l r : ℕ) := 2^(l*r)*(2*threshold l r)

/-- The two edges through a common outside vertex give a path off D. -/
lemma Bunch.witness (p : Bunch f w z X G) (q : Steps J U D G f r B)
    (out : z ∉ U) (k : threshold l r ≤ G.card) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ties w x y = X ∧ ∃ S, Route J x y 2 S ∧ Disjoint S D := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < G.card by unfold threshold at k;omega)
  have v := p.2 _ ha _ hb ne
  have x := q.inside _ ha
  have y := q.inside _ hb
  refine ⟨_,x,_,y,v.1,v.2,_,?_,disjoint_union_left.mpr ⟨q.dis _ ha,q.dis _ hb⟩⟩
  exact (Route.one (q.sub ha) (q.src _ ha) (p.1 _ ha)
    (fun eq => out (eq ▸ x))).snoc (q.sub hb) (p.1 _ hb) (q.src _ hb)
      (fun eq => out (eq.symm ▸ y)) (q.unique _ ha _ hb ne v.1 _ (p.1 _ ha) (p.1 _ hb))

lemma clean_even (p : Profile J U D w φ l) (n : Fintype.card I ≤ l*r)
    (q : Steps J U D E f r B) (rank : ∀ e ∈ J, e.card ≤ r) :
    ∃ F ⊆ E, E.card ≤ F.card + smallLoss l r * B * U.card ∧
      ∀ X G, G ⊆ F → threshold l r ≤ G.card → SomeBunch U f w X G →
        0 < φ X → φ X%2=1 := by
  let P := fun (X : Finset I) G => 0 < φ X ∧ φ X%2=0 ∧ SomeBunch U f w X G
  have down (X) : Hered (P X) := by
    rintro T G s ⟨m,t,z,u,h,k⟩
    exact ⟨m,t,z,u,fun _ x => h _ (s x),fun _ x _ y => k _ (s x) _ (s y)⟩
  have pk : 0 < threshold l r/2 := by unfold threshold; omega
  obtain ⟨F,s,sz,a⟩ := clean f E P down (threshold l r*B) _ pk (by
    intro X G t ne h
    have good (e) (m : e ∈ G) : Rich (SomeBunch U f w X) (threshold l r/2) G e := by
      obtain ⟨L,k,u,b,_,_,w⟩ := (h _ m).2
      exact ⟨L,k,u,b,w⟩
    have T : Fan J U D G f w X l r B := ⟨q.shrink t,n,fun e m => (h _ m).1,good⟩
    obtain ⟨e,m⟩ := ne
    obtain ⟨_,_,_,_,pos,ev,_⟩ := (h _ m).2
    have seen : Seen U w X := by
      obtain ⟨L,sub,v,k,z,out,b⟩ := good _ m
      obtain ⟨c,hc,i,hi,nn⟩ := one_lt_card.mp (show 1 < L.card by unfold threshold at k;omega)
      have j := b.2 _ hc _ hi nn
      exact ⟨_,q.inside _ (t (sub hc)),_,q.inside _ (t (sub hi)),j.1,j.2⟩
    obtain ⟨y,hy,S,w,d,eq⟩ := T.even rank (mem_image_of_mem _ m) (by omega)
      ((p.max _ seen).trans (Nat.sub_le _ _)) ev
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact p.ban _ seen pos _ (q.inside _ (t hx)) _ (q.inside _ (t m)) w.ne.symm eq _ w.rev d)
  refine ⟨F,s,sz.trans (Nat.add_le_add_left ?_ _),?_⟩
  · have u : E.image f ⊆ U := by
      intro x h
      obtain ⟨e,m,rfl⟩ := mem_image.mp h
      exact q.inside _ m
    rw [Fintype.card_finset]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) n)
      (Nat.mul_le_mul_left _ (card_le_card u))).trans
    unfold smallLoss
    exact le_of_eq (by ring)
  intro X G t k b pos
  by_contra! e
  exact a X G t (by omega) ⟨pos,by omega,b⟩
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

namespace History
variable (H₁ : History J R₀ U D w path φ M₀ A r l g h b)
include H₁

lemma reserve (ctrl : g=0 → Controlled J r l b R₀) (hr : 3 ≤ r) (hl : g+2*h < l)
    (pb : 0 < b) :
    ∃ Q : Finset V, Disjoint Q U ∧ D ⊆ Q ∧ Q.card ≤ (allowance l r l + 1)*b*U.card ∧
    ∀ X, Seen U w X → g=0 → M₀ X →
      ∃ P : Track J U D R₀ w X path r l h b (φ X),
        l ≤ 4*P.i+5 → P.zone (2*P.i+2) ⊆ Q ∪ U := by
  have pay (X) : ∃ Z : Finset V, 4*2^(l*r)*Z.card ≤ b*U.card ∧
      (Seen U w X → g=0 → M₀ X → ∃ P : Track J U D R₀ w X path r l h b (φ X),
        l ≤ 4*P.i+5 → P.zone (2*P.i+2) ⊆ Z) := by
    by_cases m : Seen U w X ∧ g=0 ∧ M₀ X
    case neg =>
      exact ⟨∅,by simp,fun a u t => (m ⟨a,u,t⟩).elim⟩
    obtain ⟨i,e,w⟩ := m
    obtain ⟨P⟩ := H₁.data _ i w
    by_cases k : l ≤ 4*P.i+5
    · exact ⟨_,P.costA (ctrl e) k,fun _ _ _ => ⟨P,fun _ => Subset.rfl⟩⟩
    exact ⟨∅,by simp,fun _ _ _ => ⟨P,fun h => (k h).elim⟩⟩
  choose F a z using pay
  let R := univ.biUnion F
  have size : 4*R.card ≤ b*U.card := paid_union F (H₁.cores hr hl) (by positivity) a
  refine ⟨D ∪ (R \ U),disjoint_union_left.mpr ⟨H₁.prior.miss,disjoint_left.mpr
    (fun _ h => (mem_sdiff.mp h).2)⟩,subset_union_left,?_,?_⟩
  · have p := H₁.budget hl
    have u := Nat.mul_le_mul_right U.card (Nat.le_mul_of_pos_right (allowance l r l) pb)
    have v := card_le_card (show R \ U ⊆ R from sdiff_subset)
    apply (card_union_le _ _).trans
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    omega
  intro X hx e w
  obtain ⟨P,u⟩ := z X hx e w
  refine ⟨P,?_⟩
  intro k v m
  by_cases q : v ∈ U
  · exact mem_union_right _ q
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨X,mem_univ _,u k m⟩,q⟩))

/-- The reserve is fixed before selecting any steps. -/
theorem prune_core (ctrl : g=0 → Controlled J r l b R₀) (hr : 3 ≤ r)
    (top : g+2*h+2 ≤ l) (pb : 0 < b) (rank : ∀ e ∈ J, e.card ≤ r) :
    ∃ Q : Finset V, Disjoint Q U ∧ D ⊆ Q ∧ Q.card ≤ (allowance l r l + 1)*b*U.card ∧
    ∀ E : Family V, ∀ f, Steps J U D E f r B → (∀ e ∈ E, Disjoint e Q) →
      ∃ F ⊆ E, E.card ≤ F.card + smallLoss l r * B * U.card ∧
        Clean F U f w l r (Regular U w φ M₀ g) := by
  obtain ⟨Q,d,s,k,hq⟩ := H₁.reserve ctrl hr (by omega) pb
  refine ⟨Q,d,s,k,?_⟩
  intro E f q off
  obtain ⟨F,t,u,p⟩ := clean_even H₁.profile (H₁.arity hr (by omega)) q rank
  refine ⟨F,t,u,?_⟩
  rintro X G a sz ⟨z,m,v⟩
  have sub := a.trans t
  obtain ⟨x,hx,y,hy,ne,eq,S,j,c⟩ := v.witness (q.shrink sub) m sz
  have seen : Seen U w X := ⟨x,hx,y,hy,ne,eq⟩
  have odd := p X G a sz ⟨z,m,v⟩
  by_cases hard : g=0 ∧ M₀ X
  case neg =>
    have lo : 2 ≤ φ X := by
      by_cases eg : g=0
      · have := H₁.lengths.main _ seen eg (fun u => hard ⟨eg,u⟩)
        omega
      have := (H₁.lengths.rev _ seen (by omega)).1
      omega
    have e := odd (by omega)
    exact ⟨seen,by omega,e,fun a u => (hard ⟨a,u⟩).elim⟩
  obtain ⟨eg,mark⟩ := hard
  obtain ⟨P,bound⟩ := hq X seen eg mark
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by unfold threshold at sz;omega)
  have forced := P.forced H₁.prior q sub v m sz he
  have small : 4*P.i+5 < l := by
    by_contra! k
    have f' := bound k (P.inA (f e) (q.inside _ (sub he)) forced)
    exact (mem_union.mp f').elim (disjoint_left.mp (off _ (sub he)) (v.1 _ he)) m
  have pos := P.thin (by omega)
  have od := odd pos
  have ol : l%2=1 := by have := H₁.lengths.even _ seen;omega
  have b : l ≤ 2*P.i+1+P.t := by
    by_contra! k
    have b := P.short (2*P.i+1) (by have := P.pos;omega) k ol (by omega)
    rw [show 2*P.i+1+1-2*P.i=2 by omega] at b
    exact b _ hx _ hy ne eq _ j c
  have := P.length
  exact ⟨seen,by omega,od,by omega⟩
end History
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

def Allowed (U : Finset V) (w : V → I → ℕ) (φ : Finset I → ℕ)
    (M : Finset I → Prop) (g l r : ℕ) (X : Finset I) : Prop :=
  Regular U w φ M g X ∧ ∃ S ⊆ U, threshold l r ≤ S.card ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ties w x y = X

lemma allowed_clean (s : Steps J U D E f r B) (k : Clean E U f w l r (Regular U w φ M₀ g)) :
    Clean E U f w l r (Allowed U w φ M₀ g l r) := by
  intro X G sub sz z
  refine ⟨k X G sub sz z,G.image f,image_subset_iff.mpr (fun _ a => s.inside _ (sub a)),?_,?_⟩
  · rw [card_image_of_injOn]
    · exact sz
    exact fun x hx y hy e => Classical.byContradiction fun n => (z.choose_spec.2.2 x hx y hy n).1 e
  intro x hx y hy ne
  obtain ⟨a,i,rfl⟩ := mem_image.mp hx
  obtain ⟨b,j,rfl⟩ := mem_image.mp hy
  exact (z.choose_spec.2.2 a i b j (fun e => ne (congrArg f e))).2

def Valid (J : Family V) (R₀ U : Finset V) (r l g h b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (D : Finset V) (w : V → I → ℕ)
    (path : V → Finset V) (φ : Finset I → ℕ) (M : Finset I → Prop),
    History J R₀ U D w path φ M (Allowed U w φ M g l r) r l g h b

lemma common_head (no : NoCycle J l) (hl : 4 ≤ l)
    (a : {x,z} ∈ J) (c : {y,z} ∈ J) (ne : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) (o : z ∈ D) :
    Ban J D x y (l-2) := by
  intro S p d
  have h : Route J x y 2 ({x,z} ∪ {y,z}) := by
    refine (Route.one a (by simp) (by simp) xz).snoc c (by simp) (by simp) yz.symm ?_
    intro w u v
    simp only [mem_insert,mem_singleton] at u v
    grind
  refine no.two p h (by omega) le_rfl (by omega) ?_
  intro i hi t
  have iz : i ≠ z := fun e => disjoint_left.mp d hi (e.symm ▸ o)
  simp only [mem_union,mem_insert,mem_singleton] at t
  tauto

theorem roots (hl : 4 ≤ l) (rg : g=0 ∨ Range l g)
    (no : NoCycle J l) (s : U ⊆ R₀) (base : Base J r l g U) :
    Valid J R₀ U r l g 0 b := by
  by_cases eg : g = 0
  · simp only [Base,eg,ite_true] at base
    obtain ⟨v,rfl⟩ := base
    refine ⟨Fin 2,inferInstance,inferInstance,∅,fun x _ => idx x,fun x => {x},
      fun _ => 0,fun _ => False,?_⟩
    have ns : ∀ X, ¬Seen {v} (fun x (_ : Fin 2) => idx x) X := by simp [Seen]
    exact ⟨by simp,by simp,s,by simp,⟨by simp,by simp,by simp,by simp⟩,
      ⟨by simp [ns],by simp [ns],by simp [ns]⟩,⟨by simp [ns],by simp [ns],by simp [ns],
      by simp [ns],by simp [ns]⟩,fun _ a => a.1,fun _ _ _ _ _ i => (ns _ i).elim,by simp⟩
  have range := rg.resolve_left eg
  obtain ⟨D,f,d,c,q,m⟩ := (show Roots J r l g U by simpa [Base,eg] using base)
  let w := fun x (i : Fin 2) => if i=0 then idx x else idx (f x)
  let a := fun X : Finset (Fin 2) => if 1 ∈ X then l-2 else l-g
  have k := range.1
  have b₁ := range.2.1
  have words (x) (_ : x ∈ U) (v) (_ : v ∈ U) (eq : ties w x v = ties w v v) : x = v := by
    have z : 0 ∈ ties w x v := by rw [eq];simp [ties]
    exact sameIdx (by simpa [w] using (mem_filter.mp z).2)
  have mx (X) : a X ≤ l-2 := by unfold a;split <;> omega
  have outside (x) (u : x ∈ U) : x ≠ f x :=
    fun eq => disjoint_left.mp d (q _ u).1 (eq ▸ u)
  refine ⟨Fin 2,inferInstance,inferInstance,D,w,fun x => {x},a,fun _ => False,
    ⟨by simp,words,s,by simpa [allowance] using c,⟨d,by simp,by simp,by simp⟩,
      ⟨fun X _ => mx _,?_,?_⟩,⟨?_,by simp [eg],by simp [eg],?_,by simp [eg]⟩,fun _ i => i.1,
      ?_,by simp⟩⟩
  · intro X _ _ x hx y hy ne eq
    subst X
    by_cases z : f x = f y
    · have tt : a (ties w x y) = l-2 := by simp [a,w,ties,z]
      rw [tt]
      exact common_head no hl (q _ hx).2 (by rw [z];exact (q _ hy).2) ne
        (outside _ hx) (by rw [z];exact outside _ hy) (q _ hx).1
    have tt : a (ties w x y) = l-g := by simp [a,w,ties,mt sameIdx z]
    rw [tt]
    exact m _ hx _ hy ne z
  · intro X Y _ _ _ _ _ p v
    unfold a at p v
    simp only [mem_inter] at p v
    split_ifs at * <;> first | omega | tauto
  · intro X _ lo go
    unfold a;split <;> omega
  · intro X _ _
    have := range.2.2.1
    have half : 2 ≤ l/2 := by omega
    unfold a
    split <;> omega
  intro top X Y ix iy _ low
  have u := ix.1.2.1
  have v := iy.1.2.1
  unfold a at low u v
  simp only [mem_inter] at low
  split_ifs at * <;> first | omega | tauto
end LooseRamsey.Cyc
