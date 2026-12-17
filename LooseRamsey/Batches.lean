module

public import LooseRamsey.Starts
public import LooseRamsey.Pack
public import LooseRamsey.Block

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Local selection and charging for failed choices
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

def Priced (U : Finset V) (b K : ℕ) (E : Family V) :=
  (∀ e ∈ E, e.Nonempty ∧ Disjoint e U) ∧ cost b E ≤ (K:ℝ)
def Lists (E : Family V) (e : Finset V) := ∃ a ∈ E, a ⊆ e
lemma Lists.more (k : Lists E e) (s : E ⊆ F) : Lists F e :=
  k.imp fun _ h => ⟨s h.1,h.2⟩

lemma Priced.more (a : Priced U b K E) (s : W ⊆ U) (z : K ≤ B) : Priced W b B E :=
  ⟨fun _ m => ⟨(a.1 _ m).1,(a.1 _ m).2.mono_right s⟩,a.2.trans (by exact_mod_cast z)⟩

lemma Priced.add (a : Priced U b K E) (z : Priced U b B F) : Priced U b (K+B) (E ∪ F) := by
  refine ⟨fun _ h => (mem_union.mp h).elim (a.1 _) (z.1 _),?_⟩
  rw [Nat.cast_add]
  apply le_trans _ (add_le_add a.2 z.2)
  have h : 0 ≤ cost b (E ∩ F) := sum_nonneg fun _ _ => by positivity
  apply (le_add_of_nonneg_right h).trans
  exact le_of_eq (sum_union_inter (s₁:=E) (s₂:=F) (f:=fun e => ((b:ℝ)⁻¹)^e.card))

lemma Priced.all {α : Type} {L : α → Family V} {A : Finset α}
    (a : ∀ i ∈ A, Priced U b K (L i)) : Priced U b (A.card*K) (A.biUnion L) := by
  induction A using Finset.induction_on with
  | empty => simp [Priced,cost]
  | @insert x A h ih =>
    rw [biUnion_insert,card_insert_of_notMem h,add_mul,one_mul,add_comm]
    exact (a _ (mem_insert_self _ _)).add (ih fun _ m => a _ (mem_insert_of_mem m))

lemma uniform_cost (pb : 0 < b) (s : ∀ e ∈ E, Disjoint e U ∧ n ≤ e.card)
    (p : 0 < n) (cnt : E.card ≤ K*b^n) : Priced U b K E := by
  refine ⟨fun _ h => ⟨card_pos.mp (p.trans_le (s _ h).2),(s _ h).1⟩,?_⟩
  have b₀ : (1:ℝ) ≤ b := by exact_mod_cast pb
  have bi : (b:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ b₀
  calc
    cost b E ≤ ∑ _e ∈ E, ((b:ℝ)⁻¹)^n := sum_le_sum fun e h =>
      pow_le_pow_of_le_one (by positivity) bi (s _ h).2
    _ = (E.card:ℝ) / (b:ℝ)^n := by simp [inv_pow,div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast cnt)

lemma singles (pb : 0 < b) (d : Disjoint R U) (a : R.card ≤ K*b) :
    Priced U b K (R.image fun v => {v}) := by
  apply uniform_cost (n:=1) pb _ (by decide) (card_image_le.trans (by simpa using a))
  intro e h
  obtain ⟨v,i,rfl⟩ := mem_image.mp h
  simp [disjoint_left.mp d i]

def erased (u : V) (G : Family V) := G.image fun e => e.erase u

lemma erase_price (pb : 0 < b) (p : 0 < n) (cnt : E.card ≤ K*b^n)
    (info : ∀ e ∈ E, u ∈ e ∧ Only e U u ∧ n+1 ≤ e.card) :
    Priced U b K (erased u E) := by
  apply uniform_cost pb _ p (card_image_le.trans cnt)
  intro e h
  obtain ⟨e,i,rfl⟩ := mem_image.mp h
  obtain ⟨m,o,s⟩ := info e i
  rw [card_erase_of_mem m]
  exact ⟨disjoint_left.mpr fun v j k =>
    (mem_erase.mp j).1 (o _ (mem_erase.mp j).2 k),by omega⟩

lemma erases (u : V) (m : e ∈ G) : Lists (erased u G) e :=
  ⟨_,mem_image.mpr ⟨_,m,rfl⟩,erase_subset _ _⟩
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

def power (t : ℕ) := if t = 0 then 2 else 3
def codeg (l r : ℕ) := (l*r+1)^r
def penalty (l r K : ℕ) := K*codeg l r + K*(l*r) + K*K*codeg l r

lemma for_light (mo : Model H J r l)
    (sub : E ⊆ H) (a : ∀ e ∈ E, u ∈ e ∧ ∃ v ∈ R, v ∈ e ∧ {u,v} ∉ J)
    (out : u ∉ R) : E.card ≤ R.card * codeg l r := by
  apply byCover E R (fun v => if {u,v} ∈ J then ∅ else through H {u,v})
  · intro e m
    obtain ⟨h,v,i,j,k⟩ := a _ m
    refine ⟨v,i,?_⟩
    rw [ite_eq_right k]
    exact mem_filter.mpr ⟨sub m,insert_subset h (singleton_subset_iff.mpr j)⟩
  intro v i
  split
  · simp
  rename_i k
  exact mo.deg _ (card_pair (show u ≠ v from fun e => out (e.symm ▸ i))).ge (.inr k)

lemma for_large (mo : Model H J r l)
    (sub : E ⊆ H) (a : ∀ e ∈ E, u ∈ e ∧ ∃ v ∈ R, v ∈ e ∧ ∃ z ∈ R, z ∈ e ∧ v ≠ z)
    (out : u ∉ R) : E.card ≤ R.card*R.card * codeg l r := by
  rw [←card_product]
  apply byCover E (R ×ˢ R) (fun p => if p.1=p.2 then ∅ else through H {u,p.1,p.2})
  · intro e m
    obtain ⟨h,v,i,j,z,k,g,n⟩ := a _ m
    refine ⟨(v,z),mem_product.mpr ⟨i,k⟩,?_⟩
    rw [ite_eq_right n]
    exact mem_filter.mpr ⟨sub m,insert_subset h (insert_subset j (singleton_subset_iff.mpr g))⟩
  rintro ⟨v,z⟩ h
  obtain ⟨i,j⟩ := mem_product.mp h
  split
  · simp
  rename_i n
  have sz : ({u,v,z} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨u,v,z,fun e => out (e.symm ▸ i),fun e => out (e.symm ▸ j),n,rfl⟩
  exact mo.deg _ (by rw [sz];decide) (.inl sz.ge)

lemma failure_price (mo : Model H J r l) (hl : 4 ≤ l) (pb : 0 < b)
    (sub : E ⊆ H) (a : ∀ e ∈ E, Choose J r l t u e ∧ Only e U u)
    (out : u ∉ R) (bound : R.card ≤ K*b^power t) :
    ∃ L, Priced U b (penalty l r K) L ∧ ∀ e ∈ E, ¬Lists L e → Options J r l t u e R := by
  let A := E.filter fun e => ∃ v ∈ R, v ∈ e ∧ {u,v} ∉ J
  have c := for_light (u:=u) (R:=R) mo (show A ⊆ H from (filter_subset _ _).trans sub)
    (fun e i => ⟨(a _ (mem_filter.mp i).1).1.1,(mem_filter.mp i).2⟩) out
  have ca : Priced U b (K*codeg l r) (erased u A) := by
    apply erase_price (n:=power t) pb (by unfold power;split <;> decide)
    · rw [mul_right_comm]
      exact c.trans (Nat.mul_le_mul_right _ bound)
    intro e m
    have i := (mem_filter.mp m).1
    obtain ⟨z,h⟩ := a _ i
    refine ⟨z.1,h,?_⟩
    unfold power;split
    · exact (mo.rank _ (sub i)).1
    exact z.2.2.1 (by omega)
  by_cases k : t=0
  case neg =>
    refine ⟨_,ca.more Subset.rfl (by unfold penalty;omega),?_⟩
    intro e m n
    apply (a _ m).1.2.2.2 R out _ (fun a => (k a).elim)
    intro v i j
    by_contra f
    exact n (erases u (mem_filter.mpr ⟨m,v,i,j,f⟩))
  subst t
  have size : R.card ≤ K*b^2 := bound
  let B := E.filter fun e => 5 ≤ e.card ∧ ∃ v ∈ R, v ∈ e ∧ ∃ z ∈ R, z ∈ e ∧ v ≠ z
  have f := for_large (u:=u) (R:=R) mo (show B ⊆ H from (filter_subset _ _).trans sub)
    (fun e i => ⟨(a _ (mem_filter.mp i).1).1.1,(mem_filter.mp i).2.2⟩) out
  have cb : Priced U b (K*K*codeg l r) (erased u B) := by
    apply erase_price (n:=4) pb (by decide)
    · apply (f.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul size size))).trans
      exact le_of_eq (by ring)
    intro e m
    obtain ⟨i,j,_⟩ := mem_filter.mp m
    exact ⟨(a _ i).1.1,(a _ i).2,j⟩
  let D := R.filter fun v => Link J v u
  let C := E ∩ triads J u D
  have cc : Priced U b (K*(l*r)) (erased u C) := by
    apply erase_price (n:=2) pb (by decide)
    · rw [mul_right_comm]
      exact (card_le_card inter_subset_right).trans ((triangles mo hl
        (fun _ i => (mem_filter.mp i).2)).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans size)))
    intro e m
    have i := (mem_inter.mp m).1
    exact ⟨(a _ i).1.1,(a _ i).2,(mo.rank _ (sub i)).1⟩
  refine ⟨_,(ca.add cc).add cb,?_⟩
  intro e m n
  have heavy (v) (i : v ∈ R) (j : v ∈ e) : {u,v} ∈ J := by
    by_contra z
    exact n ((erases u (mem_filter.mpr ⟨m,v,i,j,z⟩)).more
      (subset_union_left.trans subset_union_left))
  apply (a _ m).1.2.2.2 R out heavy
  intro _ v i j z o p d
  constructor
  · by_contra! lo
    exact n ((erases u (mem_filter.mpr ⟨m,lo,v,i,j,z,o,p,d⟩)).more subset_union_right)
  rintro ⟨eq,w⟩
  have here (x) (h : x ∈ R) (s : x ∈ e) : x ∈ D :=
    mem_filter.mpr ⟨h,Link.swap ⟨fun m => out (m.symm ▸ h),heavy x h s⟩⟩
  have h : e ∈ C := mem_inter.mpr ⟨m,mem_biUnion.mpr ⟨v,here v i j,
    mem_image.mpr ⟨z,mem_filter.mpr ⟨here z o p,d,w⟩,eq.symm⟩⟩⟩
  exact n ((erases u h).more (subset_union_right.trans subset_union_left))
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

structure Names (V : Type) where
  x : V
  y : V
  z : V

def echo (J : Family V) (t : ℕ) (a : Names V) (v : V) := Repeat J t a.x a.y a.z v
def uses (E : Family V) (v : V) := E.filter fun e => v ∈ e

/-- Insertions may repeat a vertex only if one of the two steps can
use it as an exceptional vertex. A colouring will later force both. -/
def Batch (J : Family V) (U : Finset V) (r l t b : ℕ) (u : V) (E : Family V) :=
  (∀ v ∉ U, (uses E v).card ≤ b^2) ∧
    ∃ a : Finset V → Names V,
    (∀ e ∈ E, EndsAt J r l t u e (a e).x (a e).y (a e).z) ∧
    ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ v ∈ e, v ∈ e' → v ∉ U →
      echo J t (a e) v ∨ echo J t (a e') v

def previous (U : Finset V) (E : Family V) := E.biUnion id \ U
def full (U : Finset V) (b : ℕ) (E : Family V) :=
  univ.filter fun v => v ∉ U ∧ b^2 ≤ (uses E v).card

lemma Batch.insert (h : Batch J U r l t b u E) (n : e ∉ E)
    (o : Options J r l t u e (previous U E))
    (d : Disjoint e (full U b E)) : Batch J U r l t b u (insert e E) := by
  obtain ⟨s,a,k,p⟩ := h
  obtain ⟨x,y,z,i,j⟩ := o
  constructor
  · intro v m
    by_cases w : v ∈ e
    · have lt : (uses E v).card < b^2 := lt_of_not_ge fun q =>
        disjoint_left.mp d w (mem_filter.mpr ⟨mem_univ _,m,q⟩)
      rw [uses,filter_insert,ite_eq_left w]
      exact (card_insert_le _ _).trans lt
    simpa [uses,filter_insert,w] using s v m
  let f := fun g => if g=e then (⟨x,y,z⟩ : Names V) else a g
  have old (g) (m : g ∈ E) : f g = a g := ite_eq_right fun d : g=e => n (d ▸ m)
  have good (g) (m : g ∈ E) (v) (w : v ∈ g) (u : v ∉ U) (r : v ∈ e) : echo J t (f e) v := by
    simp only [echo,f,ite_true]
    exact j v (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g,m,w⟩,u⟩) r
  refine ⟨f,?_,?_⟩
  · intro g m
    rcases mem_insert.mp m with rfl|w
    · simpa [f] using i
    rw [old _ w];exact k g w
  intro g m g' m' ne v hv hv' out
  rcases mem_insert.mp m with rfl|w
  · exact .inl (good _ ((mem_insert.mp m').resolve_left ne.symm) _ hv' out hv)
  rcases mem_insert.mp m' with rfl|w'
  · exact .inr (good _ w _ hv out hv')
  rw [old _ w,old _ w']
  exact p _ w _ w' ne _ hv hv' out

lemma frequent (a : ∀ e ∈ E, e.card ≤ r) :
    (full U b E).card*b^2 ≤ E.card*r := by
  calc
    _ = ∑ _ ∈ full U b E, b^2 := by simp
    _ ≤ ∑ v ∈ full U b E, (uses E v).card := sum_le_sum fun _ h => (mem_filter.mp h).2.2
    _ ≤ ∑ v, (uses E v).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ e ∈ E, e.card := by
      simp_rw [show ∀ w, (uses E w).card =
        ∑ e ∈ E, if w ∈ e then 1 else (0:ℕ) by intro;simp [uses]]
      rw [sum_comm];simp
    _ ≤ ∑ _ ∈ E, r := sum_le_sum a
    _ = _ := by simp

def localFee (l r K : ℕ) := K*r + penalty l r (K*r)

/-- Either take a full batch at this start, or cover all its candidates. -/
lemma local_choice (mo : Model H J r l) (hl : 4 ≤ l) (pb : 0 < b) (hu : u ∈ U)
    (sub : E ⊆ H) (a : ∀ e ∈ E, Choose J r l t u e ∧ Only e U u) (K : ℕ) :
    (∃ F ⊆ E, Batch J U r l t b u F ∧ K*b^power t ≤ F.card) ∨
    ∃ L, Priced U b (localFee l r K) L ∧ ∀ e ∈ E, Lists L e := by
  let A := E.powerset.filter fun F => Batch J U r l t b u F
  have n : ∅ ∈ A := mem_filter.mpr ⟨by simp,by
    exact ⟨by simp [uses],fun _ => ⟨u,u,u⟩,by simp⟩⟩
  obtain ⟨F,m,mx⟩ := exists_max_image A card ⟨_,n⟩
  obtain ⟨s,h⟩ := mem_filter.mp m
  have sub' := mem_powerset.mp s
  by_cases k : K*b^power t ≤ F.card
  · exact .inl ⟨F,sub',h,k⟩
  right
  have ranks (e) (m : e ∈ F) : e.card ≤ r := (mo.rank _ (sub (sub' m))).2
  have size : F.card*r ≤ K*r*b^power t := by
    rw [mul_right_comm K];exact Nat.mul_le_mul_right _ (le_of_not_ge k)
  have prev : (previous U F).card ≤ K*r*b^power t :=
    (card_le_card sdiff_subset).trans ((total F id ranks).trans size)
  have sat : (full U b F).card ≤ K*r*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    apply ((frequent ranks).trans size).trans
    rw [mul_assoc (K*r) b,←pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb (by unfold power;split <;> decide))
  have p := singles pb (U:=U) (disjoint_left.mpr fun _ m => (mem_filter.mp m).2.1) sat
  obtain ⟨L,c,f⟩ := failure_price mo hl pb sub a (fun m => (mem_sdiff.mp m).2 hu) prev
  refine ⟨_,p.add c,?_⟩
  intro e me
  by_contra z
  have o := f e me (fun k => z (k.more subset_union_right))
  have dis : Disjoint e (full U b F) := disjoint_left.mpr fun v i j =>
    z ⟨{v},mem_union_left _ (mem_image.mpr ⟨v,j,rfl⟩),singleton_subset_iff.mpr i⟩
  by_cases old : e ∈ F
  · obtain ⟨x,y,z,a',t⟩ := o
    have out : x ∉ U := fun k => a'.left.2 ((a _ me).2 _ a'.left.1 k)
    exact (t _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,old,a'.left.1⟩,out⟩) a'.left.1).1 rfl
  have large := mx (insert e F) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset me sub'),
    Batch.insert h old o dis⟩)
  rw [card_insert_of_notMem old] at large
  omega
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

def pool (E : Family V) (f : Finset V → V) (u : V) := E.filter fun e => f e=u
def pairsOff (U : Finset V) (E : Family V) :=
  E.biUnion fun e => (e \ U).powersetCard 2

lemma pair_price (pb : 0 < b) (a : ∀ e ∈ E, e.card ≤ r) (c : E.card ≤ K*b^2) :
    Priced U b (K*2^r) (pairsOff U E) := by
  apply uniform_cost (n:=2) pb _ (by decide)
  · rw [mul_right_comm]
    apply (total E _ (n:=2^r) _).trans (Nat.mul_le_mul_right _ c)
    intro e m
    apply (card_le_card (show (e \ U).powersetCard 2 ⊆ (e \ U).powerset from
      fun _ i => mem_powerset.mpr (mem_powersetCard.mp i).1)).trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_le_card sdiff_subset).trans (a e m))
  intro e m
  obtain ⟨v,_,p⟩ := mem_biUnion.mp m
  obtain ⟨s,n⟩ := mem_powersetCard.mp p
  exact ⟨disjoint_left.mpr fun _ i => (mem_sdiff.mp (s i)).2,n.ge⟩

def Separate (f : Finset V → V) (E : Family V) :=
  ∀ e ∈ E, ∀ d ∈ E, f e ≠ f d → ∀ v ∈ e, v ∈ d → Only e d v

def Many (J : Family V) (U : Finset V) (E : Family V) (f : Finset V → V)
    (τ : Finset V → ℕ) (r l b K : ℕ) :=
  Separate f E ∧ ∀ u ∈ E.image f, ∃ t, (∀ e ∈ pool E f u, τ e=t) ∧
    Batch J U r l t b u (pool E f u) ∧ K*b^power t ≤ (pool E f u).card

lemma Many.grow (h : Many J U E f τ r l b K) (un : u ∉ E.image f)
    (core : ∀ e ∈ E, Only e U (f e))
    (sub : ∀ e ∈ F, f e = u ∧ τ e=t ∧ Only e U u ∧ ¬Lists (pairsOff U E) e)
    (batch : Batch J U r l t b u F) (low : K*b^power t ≤ F.card) :
    Many J U (E ∪ F) f τ r l b K := by
  have cross (e) (i : e ∈ E) (d) (j : d ∈ F) (v) (a : v ∈ e) (k : v ∈ d) :
      Only e d v := by
    have out (v) (m : v ∈ e) (n : v ∈ d) : v ∉ U := fun z =>
      un (mem_image.mpr ⟨e,i,(core _ i v m z).symm.trans ((sub _ j).2.2.1 _ n z)⟩)
    intro w m n
    by_contra ne
    exact (sub _ j).2.2.2 ⟨{w,v},mem_biUnion.mpr ⟨e,i,mem_powersetCard.mpr
      ⟨insert_subset (mem_sdiff.mpr ⟨m,out _ m n⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a,out _ a k⟩)),card_pair ne⟩⟩,
      insert_subset n (singleton_subset_iff.mpr k)⟩
  constructor
  · intro e i d j ne v a k
    rcases mem_union.mp i with x|x <;> rcases mem_union.mp j with y|y
    · exact h.1 _ x _ y ne _ a k
    · exact cross _ x _ y _ a k
    · exact (cross _ y _ x _ k a).flip
    exact (ne ((sub _ x).1.trans (sub _ y).1.symm)).elim
  intro v m
  by_cases z : v=u
  · subst v
    have eq : pool (E ∪ F) f u = F := by
      ext e
      exact ⟨fun i => (mem_union.mp (mem_filter.mp i).1).resolve_left
        (fun j => un (mem_image.mpr ⟨_,j,(mem_filter.mp i).2⟩)),
        fun i => mem_filter.mpr ⟨mem_union_right _ i,(sub _ i).1⟩⟩
    rw [eq];exact ⟨_,fun _ i => (sub _ i).2.1,batch,low⟩
  have old (e) (j : e ∈ E ∪ F) (k : f e=v) : e ∈ E :=
    (mem_union.mp j).resolve_right (fun i => z (k.symm.trans (sub _ i).1))
  have eq : pool (E ∪ F) f v = pool E f v := by
    ext e
    rw [pool,pool,mem_filter,mem_filter]
    exact ⟨fun i => ⟨old _ i.1 i.2,i.2⟩,fun i => ⟨mem_union_left _ i.1,i.2⟩⟩
  rw [eq]
  obtain ⟨e,i,k⟩ := mem_image.mp m
  exact h.2 _ (mem_image.mpr ⟨e,old _ i k,k⟩)

lemma pools (E : Family V) (f : Finset V → V) :
    ∑ u ∈ E.image f, (pool E f u).card = E.card := by
  simpa [pool] using sum_fiberwise_of_maps_to (s:=E) (t:=E.image f) (g:=f)
    (fun e m => mem_image_of_mem _ m) (fun _ => (1:ℕ))

lemma Many.count (h : Many J U E f τ r l b K) (pb : 0 < b) :
    (E.image f).card*(K*b^2) ≤ E.card := by
  rw [←pools E f]
  calc
    _ = ∑ _ ∈ E.image f, K*b^2 := by simp
    _ ≤ _ := by
      apply sum_le_sum;intro u m
      obtain ⟨t,_,_,a⟩ := h.2 u m
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb
        (show 2 ≤ power t by unfold power;split <;> decide))) a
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

def together (l r K : ℕ) := (l+1)*localFee l r K

lemma gather (mo : Model H J r l) (hl : 4 ≤ l) (pb : 0 < b) (K : ℕ) (pk : 0 < K)
    (sub : E ⊆ H) (c : ∀ e ∈ E, Choose J r l (τ e) (f e) e ∧ Only e U (f e)) :
    ∃ G ⊆ E, Many J U G f τ r l b K ∧
      ∀ W ⊆ U, Disjoint W (G.image f) →
      ∃ L, Priced U b (W.card*together l r K) L ∧
        ∀ e ∈ E, f e ∈ W → ¬Lists (pairsOff U G) e → Lists L e := by
  let A := E.powerset.filter (fun F => Many J U F f τ r l b K)
  have empty : ∅ ∈ A := by simp [A,Many,Separate]
  obtain ⟨G,i,maxi⟩ := exists_max_image A card ⟨_,empty⟩
  obtain ⟨s,h⟩ := mem_filter.mp i
  have g := mem_powerset.mp s
  refine ⟨G,g,h,?_⟩
  intro W sw d
  let Cand := fun u t => E.filter (fun e => f e=u ∧ τ e=t ∧ ¬Lists (pairsOff U G) e)
  have per (u) (j : u ∈ W) (t) (_ : t ∈ range (l+1)) :
      ∃ L, Priced U b (localFee l r K) L ∧ ∀ e ∈ Cand u t, Lists L e := by
    have info (e) (m : e ∈ Cand u t) : Choose J r l t u e ∧ Only e U u := by
      obtain ⟨a,v,k,_⟩ := mem_filter.mp m
      rw [←v,←k];exact c e a
    rcases local_choice mo hl pb (sw j) ((filter_subset _ _).trans sub) info K with
      ⟨F,w,q,n⟩|z
    case inr => exact z
    have x := disjoint_left.mp d j
    have f₁ (e) (m : e ∈ F) : f e=u ∧ τ e=t ∧ Only e U u ∧ ¬Lists (pairsOff U G) e := by
      obtain ⟨_,y,a,b⟩ := mem_filter.mp (w m)
      exact ⟨y,a,(info _ (w m)).2,b⟩
    have a := h.grow x (fun _ i => (c _ (g i)).2) f₁ q n
    have fg : F ⊆ E := w.trans (filter_subset _ _)
    have hm := maxi (G ∪ F) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset g fg),a⟩)
    have sep : Disjoint G F := disjoint_left.mpr fun _ r z => x (mem_image.mpr ⟨_,r,(f₁ _ z).1⟩)
    rw [card_union_of_disjoint sep] at hm
    have : 0 < K*b^power t := by positivity
    omega
  choose! L p v using per
  have fee (u) (i : u ∈ W) : Priced U b (together l r K) ((range (l+1)).biUnion (L u)) := by
    simpa [together] using Priced.all (p u i)
  refine ⟨_,Priced.all fee,?_⟩
  intro e m j z
  have r : τ e ∈ range (l+1) := mem_range.mpr (Nat.lt_succ_of_le (c _ m).1.2.1)
  obtain ⟨T,hT,q⟩ := v _ j _ r e (mem_filter.mpr ⟨m,rfl,rfl,z⟩)
  exact ⟨T,mem_biUnion.mpr ⟨_,j,mem_biUnion.mpr ⟨_,r,hT⟩⟩,q⟩
end LooseRamsey.Cyc
