module

public import LooseRamsey.Batches
public import LooseRamsey.Extension

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# The cover alternative and consistent positions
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

def outlay (l r K : ℕ) := K*2^r + together l r K + 1 + (allowance l r l + 1) + exclude l r
def layerCost (l r K : ℕ) := (1+outlay l r K) * (2*ratio l r)

def available (S U Q : Finset V) (f : Finset V → V) (e : Finset V) : Prop :=
  e ⊆ S ∧ f e ∈ U ∧ Only e U (f e) ∧ Disjoint e Q

lemma pay (mo : Model H J r l) (pb : 0 < b)
    (ok : ∀ e ∈ H, f e ∈ e) (sw : W ⊆ U) (nw : W.Nonempty) (sz : U.card ≤ 2*ratio l r*W.card)
    (z : Blocked J W Z) (zs : Z.card ≤ exclude l r * U.card)
    (qu : Disjoint Q U) (qs : Q.card ≤ (allowance l r l + 1)*b*U.card)
    (g : G ⊆ H) (gs : G.card ≤ K*b^2*U.card)
    (a : Priced U b (W.card*together l r K) E)
    (c : ∀ e ∈ H, available S U Q f e → f e ∈ W → ¬Lists (pairsOff U G) e → Lists E e) :
    CanPay H f b (layerCost l r K) S U := by
  have uk : U.card ≤ U.card*b := Nat.le_mul_of_pos_right _ pb
  have A := pair_price (U:=U) (K:=K*U.card) pb
    (fun _ i => (mo.rank _ (g i)).2) (by rw [mul_right_comm];exact gs)
  have B := singles pb (show Disjoint (U \ W) W from disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2)
    ((card_le_card sdiff_subset).trans uk)
  have C := singles pb (qu.mono_right sw) (K:=(allowance l r l + 1)*U.card)
    (by rw [mul_right_comm];exact qs)
  have D := singles pb z.1.symm (zs.trans (Nat.le_mul_of_pos_right _ pb))
  have P := ((((A.more sw le_rfl).add (a.more sw (Nat.mul_le_mul_right _ (card_le_card sw)))).add B).add C).add D
  have big : 2*ratio l r ≤ layerCost l r K := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨W,sw,nw,sz.trans (Nat.mul_le_mul_right _ big),_,⟨P.1,?_,?_⟩,P.2.trans ?_⟩
  · intro e i _ h
    have m : ¬Disjoint e Z := fun d => h.not_ge (z.2 _ (mo.sub i) d)
    obtain ⟨v,j,k⟩ := not_disjoint_iff.mp m
    exact ⟨v,j,mem_union_right _ (mem_image.mpr ⟨v,k,rfl⟩)⟩
  · intro e i s m
    by_cases cut : Disjoint e Q
    case neg =>
      obtain ⟨v,j,k⟩ := not_disjoint_iff.mp cut
      exact ⟨{v},mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v,k,rfl⟩)),singleton_subset_iff.mpr j⟩
    by_cases d : Only e U (f e)
    case neg =>
      unfold Only at d;push Not at d
      obtain ⟨x,hx,k,n⟩ := d
      by_cases t : x ∈ W
      · have gt : 1 < (e ∩ W).card :=
          one_lt_card.mpr ⟨x,mem_inter.mpr ⟨hx,t⟩,f e,mem_inter.mpr ⟨ok _ i,m⟩,n⟩
        have p : ¬Disjoint e Z := fun u => gt.not_ge (z.2 _ (mo.sub i) u)
        obtain ⟨v,j,k⟩ := not_disjoint_iff.mp p
        exact ⟨{v},mem_union_right _ (mem_image.mpr ⟨v,k,rfl⟩),singleton_subset_iff.mpr j⟩
      exact ⟨{x},mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨k,t⟩,rfl⟩))),singleton_subset_iff.mpr hx⟩
    have L : Lists (pairsOff U G ∪ E) e := by
      by_cases h : Lists (pairsOff U G) e
      · exact h.more subset_union_left
      exact (c _ i ⟨s,sw m,d,cut⟩ m h).more subset_union_right
    exact L.more (subset_union_left.trans (subset_union_left.trans subset_union_left))
  norm_cast
  calc
    _ = outlay l r K * U.card := by unfold outlay;ring
    _ ≤ outlay l r K * (2*ratio l r * W.card) := Nat.mul_le_mul_left _ sz
    _ ≤ _ := by
      rw [layerCost,mul_assoc (1+_)]
      exact Nat.mul_le_mul_right _ (by omega)
def quota (l r m : ℕ) := (1+2*ratio l r)*m
def fees (l r m : ℕ) := layerCost l r (quota l r m)

lemma pick (mo : Model H J r l) (hl : 4 ≤ l) (pb : 0 < b) (pm : 0 < m)
    (choose : ∀ e ∈ H, Choose J r l (τ e) (f e) e)
    (sw : W ⊆ U) (nw : W.Nonempty) (sz : U.card ≤ ratio l r*W.card)
    (z : Blocked J W Z) (zs : Z.card ≤ exclude l r * U.card)
    (qu : Disjoint Q U) (qs : Q.card ≤ (allowance l r l + 1)*b*U.card) :
    CanPay H f b (fees l r m) S U ∨
      ∃ E, (∀ e ∈ E, e ∈ H ∧ available S U Q f e) ∧
      Many J U E f τ r l b (quota l r m) ∧ m*b^2*U.card ≤ E.card := by
  let E := H.filter (available S U Q f)
  have p (e) (i : e ∈ E) : e ∈ H ∧ available S U Q f e := mem_filter.mp i
  have k : 0 < quota l r m := by unfold quota;positivity
  obtain ⟨G,g,h,c⟩ := gather mo hl pb _ k (show E ⊆ H from filter_subset _ _)
    (fun e i => ⟨choose _ (p e i).1,(p e i).2.2.2.1⟩)
  by_cases large : m*b^2*U.card ≤ G.card
  · exact .inr ⟨G,fun _ i => p _ (g i),h,large⟩
  left
  have count := (h.count pb).trans_lt (lt_of_not_ge large)
  have sm : 2*(G.image f).card < W.card := by
    by_contra! a
    apply count.not_ge
    unfold quota
    calc
      _ ≤ m*b^2*(ratio l r*(2*(G.image f).card)) :=
        Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_left _ a))
      _ = (G.image f).card*((2*ratio l r*m)*b^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  let W' := W \ G.image f
  have s : W' ⊆ W := sdiff_subset
  have le : W.card ≤ 2*W'.card := by
    have a : W ⊆ W' ∪ G.image f := fun v i => by
      by_cases k : v ∈ G.image f
      · exact mem_union_right _ k
      exact mem_union_left _ (mem_sdiff.mpr ⟨i,k⟩)
    have := (card_le_card a).trans (card_union_le _ _)
    omega
  have n : W'.Nonempty := card_pos.mp (by have := card_pos.mpr nw;omega)
  have block : Blocked J W' Z := ⟨z.1.mono_left s,fun _ i d =>
    (card_le_card (inter_subset_inter Subset.rfl s)).trans (z.2 _ i d)⟩
  obtain ⟨L,a,d⟩ := c W' (s.trans sw) (disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2)
  have bnd : U.card ≤ 2*ratio l r*W'.card :=
    (sz.trans (Nat.mul_le_mul_left _ le)).trans_eq (by ring)
  have top : G.card ≤ quota l r m*b^2*U.card := by
    unfold quota
    exact (le_of_not_ge large).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))))
  exact pay mo pb (fun _ i => (choose _ i).1) (s.trans sw) n bnd block zs qu qs
    (fun _ i => (p _ (g i)).1) top a (fun _ i v => d _ (mem_filter.mpr ⟨i,v⟩))
lemma common_mode (ne : E.Nonempty) (a : ∀ e ∈ E, τ e ≤ l) :
    ∃ t, E.card ≤ (l+1)*(E.filter fun e => τ e=t).card := by
  let g := fun e => (⟨min (τ e) l,by omega⟩ : Fin (l+1))
  obtain ⟨F,s,⟨d,i⟩,k,p⟩ := popular E ne g
  rw [Fintype.card_fin] at k
  refine ⟨τ d,k.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro e j
  refine mem_filter.mpr ⟨s j,?_⟩
  simpa [g,min_eq_left (a _ (s j)),min_eq_left (a _ (s i))] using congrArg Fin.val (p _ j _ i)

lemma grouped (mo : Model H J r l) (ne : E.Nonempty)
    (choose : ∀ e ∈ H, Choose J r l (τ e) (f e) e)
    (p : ∀ e ∈ E, e ∈ H ∧ available S U Q f e)
    (h : Many J U E f τ r l b K) :
    ∃ F ⊆ E, E.card ≤ (l+1)*F.card ∧ Steps J U Q F f r (b^2) ∧
    ∃ (t : ℕ) (a : Finset V → Names V), K*b^power t*(F.image f).card ≤ F.card ∧
      (∀ e ∈ F, EndsAt J r l t (f e) e (a e).x (a e).y (a e).z) ∧
      ∀ e ∈ F, ∀ d ∈ F, e ≠ d → f e=f d → ∀ v ∈ e, v ∈ d → v ∉ U →
        echo J t (a e) v ∨ echo J t (a d) v := by
  obtain ⟨t,sz⟩ := common_mode ne (fun _ i => (choose _ (p _ i).1).2.1)
  let F := E.filter fun e => τ e=t
  have s : F ⊆ E := filter_subset _ _
  have batches (u) (j : u ∈ F.image f) :
      Batch J U r l t b u (pool F f u) ∧ K*b^power t ≤ (pool F f u).card := by
    obtain ⟨e,i,rfl⟩ := mem_image.mp j
    obtain ⟨v,k,a,b⟩ := h.2 _ (mem_image_of_mem f (s i))
    have eq : t=v := (mem_filter.mp i).2.symm.trans (k e (mem_filter.mpr ⟨s i,rfl⟩))
    subst v
    have z : pool F f (f e) = pool E f (f e) := by
      refine Subset.antisymm (filter_subset_filter _ s) (fun d m => ?_)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp m).1,k d m⟩,(mem_filter.mp m).2⟩
    rw [z];exact ⟨a,b⟩
  refine ⟨F,s,sz,⟨fun _ i => mo.sub (p _ (s i)).1,fun _ i => (mo.rank _ (p _ (s i)).1).2,
    fun _ i => (p _ (s i)).2.2.2.2,fun _ i => (choose _ (p _ (s i)).1).1,
    fun _ i => (p _ (s i)).2.2.1,fun _ i => (p _ (s i)).2.2.2.1,
    fun _ i _ j _ => h.1 _ (s i) _ (s j),?_⟩,?_⟩
  · intro u z o
    by_cases m : u ∈ F.image f
    · have k := (batches u m).1.1 z o
      simpa [uses,pool,filter_filter] using k
    have d : (F.filter fun e => f e=u ∧ z ∈ e) = ∅ := filter_eq_empty_iff.mpr
      fun _ i a => m (mem_image.mpr ⟨_,i,a.1⟩)
    simp [d]
  obtain ⟨e,i⟩ := ne
  let : Nonempty (Names V) := ⟨⟨f e,f e,f e⟩⟩
  choose! a data again using (fun u m => (batches u m).1.2)
  refine ⟨t,fun e => a (f e) e,?_,fun e m => data _ (mem_image_of_mem _ m) e
    (mem_filter.mpr ⟨m,rfl⟩),?_⟩
  · rw [mul_comm,←pools F f]
    exact le_trans (by simp : _ ≤ ∑ _ ∈ F.image f, K*b^power t)
      (sum_le_sum fun _ j => (batches _ j).2)
  intro e m d i n eq v j k o
  simp only [←eq]
  exact again _ (mem_image_of_mem _ m) _ (mem_filter.mpr ⟨m,rfl⟩)
    _ (mem_filter.mpr ⟨i,eq.symm⟩) n _ j k o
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

def dyes (r : ℕ) := (r*(2*(2*2)))^r

structure Side (J : Family V) (U : Finset V) (E : Family V)
    (f x z : Finset V → V) (r l t : ℕ) : Prop where
  tip : Tip E U f x
  color : ∀ e ∈ E, ∀ d ∈ E, x e ∈ d → x d=x e
  matching : ∀ e ∈ E, 0 < t → Fits l t ∧ z e ∈ e ∧ z e ∉ U ∧ {f e,z e} ∈ J ∧
    x e ≠ z e ∧ ∀ j, Need l t j → ¬Reach J r l {f e,z e} (x e) j
  link : ∀ e ∈ E, ∀ d ∈ E, e ≠ d → f e=f d → ∀ v ∈ e, v ∈ d → v ∉ U →
    (t=0 → {x e,v} ∈ J) ∧ (0<t → v=z e)

lemma number (hr : 3 ≤ r) (s : e.card ≤ r) :
    ∃ c : V → Fin r, Set.InjOn c (e : Set V) := by
  have b : Fintype.card e ≤ r := by simpa using s
  let c : V → Fin r := fun v =>
    if h : v ∈ e then Fin.castLE b (Fintype.equivFin e ⟨v,h⟩) else ⟨0,by omega⟩
  refine ⟨c,?_⟩
  intro x i y j eq
  change x ∈ e at i
  change y ∈ e at j
  simp only [c,dite_eq_left i,dite_eq_left j] at eq
  have z : (Fintype.equivFin e) ⟨x,i⟩ = (Fintype.equivFin e) ⟨y,j⟩ := by
    apply Fin.ext
    exact (congrArg (fun t : Fin r => t.val) eq)
  exact congrArg Subtype.val ((Fintype.equivFin e).injective z)

theorem tint (hr : 3 ≤ r) (s : Steps J U Q E f r (b^2))
    (a : Finset V → Names V)
    (data : ∀ e ∈ E, EndsAt J r l t (f e) e (a e).x (a e).y (a e).z)
    (again : ∀ e ∈ E, ∀ d ∈ E, e ≠ d → f e=f d → ∀ v ∈ e, v ∈ d → v ∉ U →
        echo J t (a e) v ∨ echo J t (a d) v) :
    ∃ F ⊆ E, E.card ≤ F.card*dyes r ∧
      ∃ (c : V → Fin r) (x y z : Finset V → V),
      (∀ e ∈ F, Set.InjOn c (e : Set V)) ∧
      Side J U F f x z r l t ∧ Side J U F f y z r l t ∧
      ∀ e ∈ F, x e ≠ y e ∨ ∃ S ⊆ e, Route J (f e) (x e) 2 S := by
  let : NeZero r := ⟨by omega⟩
  choose! c good using (fun e m => number hr (s.size e m))
  let label := fun e v =>
    (c e v,decide (v=(a e).x),decide (v=(a e).y),decide (echo J t (a e) v))
  obtain ⟨d,h⟩ := Draw.thin E id label r s.size
  let F := E.filter fun e => Draw.event e (label e) d
  have sub : F ⊆ E := filter_subset _ _
  have val (e) (i : e ∈ F) (v) (j : v ∈ e) : d v = label e v := (mem_filter.mp i).2 v j
  have eq (e) (i : e ∈ F) (g) (k : g ∈ F) (v) (j : v ∈ e) (p : v ∈ g) :
      (v=(a e).x ↔ v=(a g).x) ∧ (v=(a e).y ↔ v=(a g).y) ∧
      (echo J t (a e) v ↔ echo J t (a g) v) := by
    have h := (val _ i _ j).symm.trans (val _ k _ p)
    simp only [label,Prod.mk.injEq,decide_eq_decide] at h
    exact h.2
  have rep (e) (i : e ∈ F) (g) (k : g ∈ F) (n : e ≠ g) (u : f e=f g)
      (v) (j : v ∈ e) (p : v ∈ g) (o : v ∉ U) : Repeat J t (a e).x (a e).y (a e).z v :=
    (again _ (sub i) _ (sub k) n u _ j p o).elim id (eq _ i _ k _ j p).2.2.mpr
  let z := fun e => (a e).z
  have side (x : Finset V → V)
      (choice : ∀ e ∈ F, x e=(a e).x ∨ x e=(a e).y)
      (color : ∀ e ∈ F, ∀ g ∈ F, ∀ v ∈ e, v ∈ g → v=x e → v=x g) :
      Side J U F f x z r l t := by
    have a' (e) (h : e ∈ F) : x e ∈ e ∧ x e ∉ U := by
      have p := data e (sub h)
      have k : x e ∈ e ∧ x e ≠ f e := (choice _ h).elim
        (fun u => u.symm ▸ p.left) (fun u => u.symm ▸ p.right)
      exact ⟨k.1,fun m => k.2 (s.only _ (sub h) _ k.1 m)⟩
    refine ⟨⟨a',?_⟩,fun _ i _ j u => (color _ i _ j _ (a' _ i).1 u rfl).symm,?_,?_⟩
    · intro e i g j n p u
      have h := rep _ i _ j n u _ (a' _ i).1 (by rw [p];exact (a' _ j).1) (a' _ i).2
      exact (choice _ i).elim h.1 h.2.1
    · intro e i p
      obtain ⟨a,b,c,d,q⟩ := (data _ (sub i)).pair p
      exact ⟨a,b,fun u => c (s.only _ (sub i) _ b u),d,q _
        (mem_insert.mpr ((choice _ i).imp_right mem_singleton.mpr))⟩
    intro e i g j n u v m k o
    have h := rep _ i _ j n u _ m k o
    exact ⟨fun p => (choice _ i).elim (fun a => a.symm ▸ (h.2.2.1 p).1)
      (fun a => a.symm ▸ (h.2.2.1 p).2),h.2.2.2⟩
  refine ⟨F,sub,?_,fun v => (d v).1,fun e => (a e).x,fun e => (a e).y,z,?_,
    side _ (fun _ _ => .inl rfl) (fun _ i _ j _ v w => (eq _ i _ j _ v w).1.mp),
    side _ (fun _ _ => .inr rfl) (fun _ i _ j _ v w => (eq _ i _ j _ v w).2.1.mp),
    fun _ i => (data _ (sub i)).either⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_le_card fun _ m => mem_filter.mpr
      ⟨(mem_filter.mp m).1,(mem_filter.mp m).2⟩))
  intro e i v m x k p
  change (d v).1 = (d x).1 at p
  rw [val _ i _ m,val _ i _ k] at p
  exact good _ (sub i) m k p
def shades (l r : ℕ) := 2^(l*costF l r+r)
def before (l r : ℕ) := 2 * amp (l*r) * threshold l r + smallLoss l r
def afterCount (l r : ℕ) := 4 * waste (l*r) (threshold l r) * shades l r

lemma enough_space {X Y L C : ℕ}
    (large : (2*L + 4*C + 2*C*d + 1)*X ≤ n)
    (few : (2*L + 4*C + 2*C*d + 1)*Y ≤ n)
    (cost : n ≤ L*X + C*m) : 2*X ≤ m ∧ d*Y ≤ m := by
  simp only [add_mul,mul_assoc,one_mul] at large few
  constructor
  · by_contra! small
    have h := Nat.mul_le_mul_left C small.le
    rw [mul_left_comm] at h
    omega
  by_contra! small
  have h := Nat.mul_le_mul_left C small.le
  have a : 2*(C*m) ≤ 2*(C*(d*Y)) := Nat.mul_le_mul_left _ h
  have z : 0 < Y := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at small;omega)
  omega

lemma guards (fit : Fits l t) (miss : ∀ j, Need l t j → ¬Reach J r l U x j) :
    ∃ F : Finset V, F.card ≤ l*costF l r ∧ Guard J U x l t F := by
  let A := (range l).filter (Need l t)
  choose! F size dis out bad using (fun j (a : j ∈ A) => blocker (miss j (mem_filter.mp a).2))
  refine ⟨A.biUnion F,(total A F size).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq
    (card_range _))),disjoint_left.mpr ?_,?_,?_⟩
  · intro v i m
    obtain ⟨j,a,k⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (dis _ a) i k
  · intro m
    obtain ⟨j,a,k⟩ := mem_biUnion.mp m
    exact out _ a k
  intro j k S m
  have a : j ∈ A := mem_filter.mpr ⟨mem_range.mpr (by have := fit.2.1;unfold Need at k;omega),k⟩
  exact bad j a S (m.mono_right fun v i => mem_biUnion.mpr ⟨j,a,i⟩)
end LooseRamsey.Cyc
