module

public import LooseRamsey.Detours

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Matched pairs, transversals and blocks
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

/-- Number of agreement patterns times the constant used in the two
reverse counts. We allow a separate charge for each pattern. -/
def margin (r l : ℕ) := 4*2^(l*r)*loss r l
def span (l r : ℕ) := 2+l*r
def costF (l r : ℕ) := 100*r*l

structure Past (U D : Finset V) (path : V → Finset V) (r h : ℕ) : Prop where
  miss : Disjoint D U
  tip : ∀ x ∈ U, x ∈ path x
  inner : ∀ x ∈ U, ∀ y ∈ path x, y ≠ x → y ∈ D
  size : ∀ x ∈ U, (path x).card ≤ 2+h*r

lemma Past.only (p : Past U D path r h) (hx : x ∈ U) : Only (path x) U x := by
  intro y hy m
  by_contra o
  exact disjoint_left.mp p.miss (p.inner _ hx _ hy o) m

/-- Data for a matched meeting at distance i, with one support for each
terminal. All owners belong to the fixed ground set R₀. -/
structure Track (J : Family V) (U D R₀ : Finset V) (w : V → I → ℕ) (X : Finset I)
    (path : V → Finset V) (r l h b : ℕ) (a : ℕ) where
  i : ℕ
  t : ℕ
  owner : V → V
  mate : V → V
  leg : V → Finset V
  pos : 1 ≤ i
  age : i ≤ h
  length : a = t+1-2*i
  gap : l ≤ t+1+l/2
  short : ∀ j, 2 ≤ j → j+t < l → l%2=1 → 2*i < j+1 →
    Forbid J U D w X (j+1-2*i)
  inside : ∀ x ∈ U, owner x ∈ R₀
  diff : ∀ x ∈ U, owner x ≠ mate x
  pair : ∀ x ∈ U, {owner x,mate x} ∈ J
  incl : ∀ x ∈ U, leg x ⊆ path x
  walk : ∀ x ∈ U, ∀ v ∈ ({owner x,mate x} : Finset V), Route J v x i (leg x)
  common : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ties w x y = X →
    owner x = owner y ∧ mate x = mate y ∧
    ∀ v ∈ leg x, v ∈ path y → v ∈ ({owner x,mate x} : Finset V)
  few : margin r l * b^(2*i+1) * (U.image owner).card ≤ U.card

namespace Track
variable {a₀ : ℕ} (P : Track J U D R₀ w X path r l h b a₀)
include P

lemma thin (z : l > 4*P.i) : 0 < a₀ := by
  have := P.length
  have := P.gap
  omega

lemma safe (x : V) (m : x ∈ U) (z) (u : z ∈ ({P.owner x,P.mate x} : Finset V)) :
    z ∈ P.leg x ∧ z ≠ x := ⟨(P.walk x m z u).src,(P.walk x m z u).ne⟩

/-- The union of the exceptional regions of the owners of one pattern. -/
def zone (g : ℕ) := (U.image P.owner).biUnion (region J r l g)

lemma zone_le (ctrl : Controlled J r l b R₀) {g} (hg : g < l → Range l g) :
    (P.zone g).card ≤ (U.image P.owner).card*(loss r l*b^g) := by
  apply total
  intro y m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  exact ctrl g hg _ (P.inside _ hx)

lemma costB (ctrl : Controlled J r l b R₀) (k : l ≤ 4*P.i) :
    4*2^(l*r)*(P.zone (2*P.i+1)).card ≤ U.card := by
  have := P.pos
  apply (Nat.mul_le_mul_left _ (P.zone_le ctrl (g:=2*P.i+1) (by unfold Range;omega))).trans
  apply le_trans _ P.few
  unfold margin
  exact le_of_eq (by ring)

lemma costA (ctrl : Controlled J r l b R₀) (k : l ≤ 4*P.i+5) :
    4*2^(l*r)*(P.zone (2*P.i+2)).card ≤ b*U.card := by
  have := P.pos
  apply (Nat.mul_le_mul_left _ (P.zone_le ctrl (g:=2*P.i+2) (by unfold Range;omega))).trans
  apply le_trans _ (Nat.mul_le_mul_left b P.few)
  unfold margin
  rw [show 2*P.i+2=2*P.i+1+1 by omega,pow_succ b (2*P.i+1)]
  exact le_of_eq (by ring)

lemma inB (x : V) (m : x ∈ U) (w : Reach J r l {P.owner x,P.mate x} x (P.i+1)) :
    x ∈ P.zone (2*P.i+1) := by
  refine mem_biUnion.mpr ⟨P.owner x,mem_image_of_mem _ m,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [show (2*P.i+1)/2=P.i by omega,show 2*P.i+1-P.i=P.i+1 by omega]
  exact ⟨_,_,P.diff _ m,P.pair _ m,P.walk _ m _ (by simp),(P.walk _ m (P.mate x) (by simp)).src,w⟩

lemma inA (x : V) (m : x ∈ U) (w : Reach J r l {P.owner x,P.mate x} y (P.i+1)) :
    y ∈ P.zone (2*P.i+2) := by
  obtain ⟨R,_,q⟩ := w ∅ (by simp) (by simp) (by simp)
  refine mem_biUnion.mpr ⟨P.owner x,mem_image_of_mem _ m,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [show (2*P.i+2)/2=P.i+1 by omega,show 2*P.i+2-(P.i+1)=P.i+1 by omega]
  exact ⟨_,_,P.diff _ m,P.pair _ m,q _ (by simp),(q (P.mate x) (by simp)).src,w⟩

end Track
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

theorem dodge {L : Type} [DecidableEq L] [Fintype L] {F H : L → Finset V}
    (T : Finset L) (d : ℕ) (bound : ∀ x ∈ T, (F x ∪ H x).card ≤ d) :
    ∃ W ⊆ T, T.card ≤ W.card*2^d ∧ ∀ x ∈ W, ∀ y ∈ W,
      ∀ v ∈ F x, v ∈ H y → v ∈ H x := by
  let A := fun x => F x ∪ H x
  let c := fun x v => decide (v ∈ H x)
  obtain ⟨f,size⟩ := Draw.thin T A c d bound
  rw [Fintype.card_bool] at size
  refine ⟨_,filter_subset _ _,size,?_⟩
  intro x hx y hy v g k
  have a := (mem_filter.mp hx).2 v (show v ∈ A x from mem_union_left _ g)
  have b := (mem_filter.mp hy).2 v (show v ∈ A y from mem_union_right _ k)
  simpa [c,k] using a.symm.trans b

lemma paid_union {Y : Type} [Fintype Y] (F : Y → Finset V) {k n : ℕ}
    (size : Fintype.card Y ≤ k) (pk : 0 < k) (charge : ∀ x, 4*k*(F x).card ≤ n) :
    4*(univ.biUnion F).card ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ pk
  rw [←mul_assoc,mul_comm k]
  calc
    _ ≤ 4*k*∑ x, (F x).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ x, 4*k*(F x).card := mul_sum _ _ _
    _ ≤ ∑ _ : Y, n := sum_le_sum (fun x _ => charge x)
    _ = Fintype.card Y*n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

/-- A failure of reachability gives a small transversal. -/
lemma blocker {P : Finset V} (no : ¬Reach J r l P v i) :
    ∃ Z : Finset V, Z.card ≤ costF l r ∧ Disjoint P Z ∧ v ∉ Z ∧
      ∀ S, Disjoint S Z → (∀ u ∈ P, Route J u v i S) → False := by
  unfold Reach at no
  push Not at no
  obtain ⟨Z,z,d,e,w⟩ := no
  exact ⟨Z,z,d,e,fun S h k => by
    obtain ⟨u,m,n⟩ := w S h
    exact n (k u m)⟩

/-- If the assigned number is zero, one more edge must be impossible
once all the transversals have been added to the excluded set. -/
lemma Track.patch {a₀ : ℕ} (P : Track J U D R₀ w X path r l h b a₀)
    (past : Past U D path r h) {W : Finset V} (s : W ⊆ U)
    (out : Disjoint W (P.zone (2*P.i+1))) :
    ∃ F : V → Finset V, (∀ x ∈ W, (F x).card ≤ costF l r ∧ x ∉ F x) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ties w x y = X →
      (∀ v ∈ F y, v ∈ path x → v ∈ path y) → Ban J (D ∪ F y) x y 1 := by
  have no (x) (hx : x ∈ W) : ¬Reach J r l {P.owner x,P.mate x} x (P.i+1) :=
    fun h => disjoint_left.mp out hx (P.inB _ (s hx) h)
  choose! F pf using fun x hx => blocker (no x hx)
  refine ⟨F,fun x m => ⟨(pf x m).1,(pf x m).2.2.1⟩,?_⟩
  intro x m y n ne tie sep S p d
  obtain ⟨a,c,u⟩ := P.common _ (s m) _ (s n) ne tie
  obtain ⟨ds,df⟩ := disjoint_union_right.mp d
  have miss : Disjoint (P.leg x) (F y) := by
    refine disjoint_left.mpr ?_
    intro v lv fy
    have eq := u v lv (sep _ fy (P.incl _ (s m) lv))
    rw [a,c] at eq
    exact disjoint_left.mp (pf _ n).2.1 eq fy
  apply (pf _ n).2.2.2 (P.leg x ∪ S) (disjoint_union_left.mpr ⟨miss,df⟩)
  intro z hz
  rw [←a,←c] at hz
  refine (P.walk _ (s m) z hz).join p ?_
  intro v lv g
  by_contra h
  exact disjoint_left.mp ds g (past.inner x (s m) v (P.incl _ (s m) lv) h)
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

def allowance (l r h : ℕ) := 10*r*l + h*(1+r+l*costF l r)
def totalF (l r : ℕ) := 2^(l*r)*costF l r
def keep (l r : ℕ) := 2^(totalF l r + span l r)
def ratio (l r : ℕ) := 2*((l+1)^(3^(l*r))*keep l r)
def exclude (l r : ℕ) := allowance l r l + totalF l r + 1 + 3^(l*r)*(l*r)

/-- Data retained with a layer. The coordinate type can change at every
round. The length and cardinality bounds are uniform in that type. -/
structure History (J : Family V) (R₀ U D : Finset V) (w : V → I → ℕ) (path : V → Finset V)
    (φ : Finset I → ℕ) (M A : Finset I → Prop) (r l g h b : ℕ) : Prop where
  size : Fintype.card I ≤ 2+h*r
  word : ∀ y ∈ U, ∀ v ∈ U, ties w y v = ties w v v → y = v
  ground : U ⊆ R₀
  spent : D.card ≤ allowance l r h * U.card
  prior : Past U D path r h
  profile : Profile J U D w φ l
  lengths : Lengths U w φ M g h l
  good : Sound U w φ M A g
  detour : g+2*h+2 ≤ l → ∀ X Y, A X → A Y → Seen U w (X ∩ Y) → φ (X ∩ Y) ≤ 2 →
    Broken J U D w l X Y ∨ Broken J U D w l Y X
  data : ∀ X, Seen U w X → M X → Nonempty (Track J U D R₀ w X path r l h b (φ X))

namespace History
variable (H₁ : History J R₀ U D w path φ M₀ A r l g h b)
include H₁

lemma arity (hr : 3 ≤ r) (hl : g+2*h < l) : Fintype.card I ≤ l*r := by
  have d := Nat.mul_le_mul_right r (show h+1 ≤ l by omega)
  rw [Nat.succ_mul] at d
  exact H₁.size.trans (by omega)

lemma rules (hr : 3 ≤ r) (hl : 4 ≤ l) (top : g+2*h+2 ≤ l) :
    Rules J U D w l r A :=
  build_rules hl (H₁.arity hr (by omega)) H₁.word H₁.profile H₁.good (H₁.detour top)

lemma budget (hl : g+2*h < l) : D.card ≤ allowance l r l * U.card := by
  apply H₁.spent.trans
  unfold allowance
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega : h ≤ l)) _)

lemma cores (hr : 3 ≤ r) (hl : g+2*h < l) : Fintype.card (Finset I) ≤ 2^(l*r) := by
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) (H₁.arity hr hl)

/-- For each pattern either retain the original forbidden length, or
pay for a short list of vertices and repair the length to one. -/
lemma remedy (ctrl : g = 0 → Controlled J r l b R₀) (hl : g+2*h < l) (X : Finset I) :
    ∃ B : Finset V, 4*2^(l*r)*B.card ≤ U.card ∧
      ∃ F : V → Finset V, (∀ x ∈ U \ B, (F x).card ≤ costF l r ∧ x ∉ F x) ∧
        ∀ x ∈ U \ B, ∀ y ∈ U \ B, x ≠ y → ties w x y = X →
        (∀ v ∈ F y, v ∈ path x → v ∈ path y) → Ban J (D ∪ F y) x y (max 1 (φ X)) := by
  by_cases hard : Seen U w X ∧ φ X = 0
  case neg =>
    refine ⟨∅,by simp,fun _ => ∅,by simp,?_⟩
    simp only [sdiff_empty,union_empty]
    intro x hx y hy ne t _
    have s : Seen U w X := ⟨x,hx,y,hy,ne,t⟩
    have p : 0 < φ X := Nat.pos_of_ne_zero (fun eq => hard ⟨s,eq⟩)
    rw [max_eq_right p]
    exact H₁.profile.ban X s p x hx y hy ne t
  obtain ⟨s,z⟩ := hard
  have eg : g = 0 := by
    by_contra! a
    have := (H₁.lengths.rev _ s (Nat.pos_of_ne_zero a)).1
    omega
  have mark : M₀ X := by
    by_contra a
    have := H₁.lengths.main _ s eg a
    omega
  obtain ⟨P⟩ := H₁.data X s mark
  have k : l ≤ 4*P.i := le_of_not_gt (fun h => (P.thin h).ne' z)
  let B := P.zone (2*P.i+1)
  have d : Disjoint (U \ B) B := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨F,p,q⟩ := P.patch H₁.prior sdiff_subset d
  exact ⟨B,P.costB (ctrl eg) k,F,p,by simpa [z] using q⟩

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

namespace History
variable (H₁ : History J R₀ U D w path φ M₀ A r l g h b)
include H₁

lemma repair (ctrl : g = 0 → Controlled J r l b R₀) (hl : g+2*h < l) (hr : 3 ≤ r)
    (ne : U.Nonempty) :
    ∃ U' D', U' ⊆ U ∧ U'.Nonempty ∧ Disjoint D' U' ∧ U.card ≤ 2*(U'.card*keep l r) ∧
      D'.card ≤ (allowance l r l + totalF l r)*U.card ∧
      ∀ x ∈ U', ∀ y ∈ U', x ≠ y → Ban J D' x y (max 1 (φ (ties w x y))) := by
  choose bad cnt F cost fix using H₁.remedy ctrl hl
  let Z := univ.biUnion bad
  let S := U \ Z
  have few : 4*Z.card ≤ U.card := paid_union bad (H₁.cores hr hl) (by positivity) cnt
  have rem : U.card ≤ S.card+Z.card := card_le_card_sdiff_add_card
  have pos := card_pos.mpr ne
  have s : S ⊆ U := sdiff_subset
  have sub (X) : S ⊆ U \ bad X := by
    intro x m
    exact mem_sdiff.mpr ⟨s m,fun q => (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨X,mem_univ _,q⟩)⟩
  let L := fun x => univ.biUnion fun X => F X x
  have pay (x) (m : x ∈ S) : (L x).card ≤ totalF l r := by
    apply (total univ (fun X => F X x) (fun i _ => (cost i x (sub i m)).1)).trans
    rw [card_univ]
    exact Nat.mul_le_mul_right _ (H₁.cores hr hl)
  obtain ⟨W,ws,nc,sep⟩ := dodge (F:=L) (H:=path) S (totalF l r + span l r) (by
    intro x m
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (pay _ m)
    exact (H₁.prior.size _ (s m)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : h ≤ l)) _))
  change S.card ≤ W.card*keep l r at nc
  have wn : W.Nonempty := by
    by_contra! e
    rw [e,card_empty,zero_mul] at nc
    omega
  have wu := ws.trans s
  refine ⟨W,D ∪ W.biUnion L,wu,wn,disjoint_union_left.mpr ⟨Disjoint.mono_right wu H₁.prior.miss,?_⟩,
    by omega,?_,?_⟩
  · apply disjoint_left.mpr
    intro x m k
    obtain ⟨y,yw,xy⟩ := mem_biUnion.mp m
    have eq := H₁.prior.only (wu yw) x (sep y yw x k x xy (H₁.prior.tip _ (wu k))) (wu k)
    subst x
    obtain ⟨X,_,u⟩ := mem_biUnion.mp xy
    exact (cost X _ (sub X (ws yw))).2 u
  · rw [Nat.add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (H₁.budget hl)
      ((total _ _ (fun x m => pay _ (ws m))).trans (by rw [mul_comm];exact Nat.mul_le_mul_left _ (card_le_card wu))))
  intro x hx y hy z T p q
  let X := ties w x y
  have inL : F X y ⊆ L y := fun _ h => mem_biUnion.mpr ⟨X,mem_univ _,h⟩
  apply fix X x (sub X (ws hx)) y (sub X (ws hy)) z rfl
    (fun i m => sep y hy x hx i (inL m)) T p
  apply Disjoint.mono_right _ q
  exact union_subset_union Subset.rfl (fun _ m => mem_biUnion.mpr ⟨y,hy,inL m⟩)

theorem block (ctrl : g = 0 → Controlled J r l b R₀) (hl : g+2*h < l) (hr : 3 ≤ r)
    (rank : ∀ e ∈ J, e.card ≤ r) (ne : U.Nonempty) :
    ∃ W Z, W ⊆ U ∧ W.Nonempty ∧ Blocked J W Z ∧ U.card ≤ ratio l r * W.card ∧
      Z.card ≤ exclude l r * U.card := by
  obtain ⟨T,M,sub,tn,d,c,k,ban⟩ := H₁.repair ctrl hl hr ne
  let a := fun X => max 1 (min l (φ X))
  have bound (X) : 0 < a X ∧ a X ≤ l := by unfold a;omega
  have q (x) (hx : x ∈ T) (y) (hy : y ∈ T) (z : x ≠ y) :
      Ban J M x y (a (ties w x y)) := by
    have m := H₁.profile.max _ ⟨x,sub hx,y,sub hy,z,rfl⟩
    unfold a
    rw [min_eq_right (by omega : φ (ties w x y) ≤ l)]
    exact ban _ hx _ hy z
  obtain ⟨W,Z,p,n,j,s,t⟩ := comparison rank tn d a bound w q
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 3) (H₁.arity hr hl)
  have h₂ := card_le_card sub
  refine ⟨W,Z,p.trans sub,n,j,?_,?_⟩
  · have v := s.trans (Nat.mul_le_mul_right W.card
      (Nat.pow_le_pow_right (by omega : 0 < l+1) h₁))
    exact c.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (keep l r) v)).trans_eq
      (by unfold ratio;ring))
  · unfold exclude
    exact t.trans ((Nat.add_le_add (Nat.add_le_add k h₂)
      (Nat.mul_le_mul h₂ (Nat.mul_le_mul_right (l*r) h₁))).trans_eq (by ring))

end History
end LooseRamsey.Cyc
