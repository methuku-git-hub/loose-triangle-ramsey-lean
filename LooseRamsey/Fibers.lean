module

public import LooseRamsey.Centers
public import LooseRamsey.Colors

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset
open scoped Classical
noncomputable section
namespace Higher

open Directions
abbrev Fiber (s d : ℕ) := Fin (s^4) × W s d
abbrev Vert (F : Type) (s d : ℕ) := Point F × Fiber s d
abbrev Site (F : Type) (s : ℕ) := Point F × Fin (s^4)
abbrev Paint (F : Type) (s d r : ℕ) := Site F s → Color s d r
abbrev Draw (F : Type) (s d r : ℕ) := Centers F (Fiber s d) × Paint F s d r
variable {F : Type} [Field F] [Fintype F] {s d r : ℕ}

lemma cardFiber : Fintype.card (Fiber s d) = pop s d * (s^4)^2 := by
  rw [Fintype.card_prod,cardW,Fintype.card_fin];ring
lemma cardV : Fintype.card (Vert F s d) = pop s d * (s^4)^2 * (Fintype.card F)^3 := by
  rw [Fintype.card_prod,cardFiber]
  simp only [Point,Fintype.card_prod];ring
def loc (x : Vert F s d) : Site F s := (x.1,x.2.1)
def place (p : Site F s) (w : W s d) : Vert F s d := (p.1,p.2,w)
lemma undo (x : Vert F s d) : place (loc x) x.2.2 = x := rfl
lemma place_inj (p : Site F s) : Function.Injective (place (d:=d) p) :=
  fun _ _ h => congrArg (fun x : Vert F s d => x.2.2) h

namespace Core
variable (A : Core s d r)
def inside (E : Set (Vert F s d)) :=
  ∃ p : Site F s, ∃ e ∈ A.H, E = place p '' (e : Set (W s d))

lemma lift {p : Site F s} (e : Finset (W s d)) :
    place p ⁻¹' (place p '' (e : Set (W s d))) = e :=
  Set.preimage_image_eq _ (place_inj p)
lemma atBlock {p : Site F s} {e : Finset (W s d)} {x}
    (h : x ∈ place p '' (e : Set (W s d))) : loc x = p ∧ x.2.2 ∈ e := by
  obtain ⟨w,m,rfl⟩ := h
  exact ⟨rfl,m⟩
lemma meetp {p q : Site F s} {e f : Finset (W s d)} {x}
    (h : (place p '' (e : Set (W s d))) ∩ (place q '' (f : Set (W s d))) = {x}) :
    p = q ∧ (e : Set (W s d)) ∩ f = {x.2.2} := by
  have hx : x ∈ place p '' (e : Set (W s d)) ∩ (place q '' (f : Set (W s d))) :=
    h.symm ▸ Set.mem_singleton _
  have eq := (atBlock hx.1).1.symm.trans (atBlock hx.2).1
  subst q
  refine ⟨rfl,?_⟩
  ext w
  constructor
  · intro hw
    have m : place p w ∈ (place p '' (e : Set (W s d))) ∩ (place p '' (f : Set (W s d))) :=
      ⟨⟨w,hw.1,rfl⟩,⟨w,hw.2,rfl⟩⟩
    rw [h] at m
    exact congrArg (fun z : Vert F s d => z.2.2) (Set.mem_singleton_iff.mp m)
  · rintro (rfl : w = x.2.2)
    exact ⟨(atBlock hx.1).2,(atBlock hx.2).2⟩

lemma no_internal (E G H : Set (Vert F s d)) (e : A.inside E) (g : A.inside G) (h : A.inside H) :
    ¬ Loose E G H := by
  obtain ⟨p,u,hu,rfl⟩ := e
  obtain ⟨q,v,hv,rfl⟩ := g
  obtain ⟨z,w,hw,rfl⟩ := h
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,none⟩
  obtain ⟨rfl,uv⟩ := meetp ha
  obtain ⟨rfl,vw⟩ := meetp hb
  apply A.free u hu v hv w hw
  refine ⟨⟨_,uv⟩,⟨_,vw⟩,⟨_,(meetp hc).2⟩,?_⟩
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have bad : place p x ∈ (place p '' (u : Set (W s d))) ∩ (place p '' (v : Set (W s d))) ∩
      (place p '' (w : Set (W s d))) :=
    ⟨⟨⟨x,hx.1.1,rfl⟩,⟨x,hx.1.2,rfl⟩⟩,⟨x,hx.2,rfl⟩⟩
  rw [none] at bad
  exact bad

def Clean (S : Finset (Vert F s d)) : Prop :=
  ∀ e : Finset (Vert F s d), A.inside (e : Set (Vert F s d)) → ¬ e ⊆ S

lemma limit (S : Finset (Vert F s d)) (good : A.Clean S) (p : Point F) :
    (S.filter fun x => x.1 = p).card ≤ bound s d r := by
  let Z := S.filter fun x => x.1 = p
  have sub (b : Fin (s^4)) : (Z.filter fun x => x.2.1 = b).card ≤ cost r * pop s d := by
    let Q := univ.filter fun w : W s d => place (p,b) w ∈ S
    have ind : ∀ e ∈ A.H, ¬ e ⊆ Q := by
      intro e he se
      apply good (e.image (place (p,b))) ⟨(p,b),e,he,coe_image⟩
      intro x hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (se hw)).2
    apply le_trans _ (A.ind Q ind).le
    apply card_le_card_of_surjOn (place (p,b))
    intro x hx
    obtain ⟨m,g⟩ := mem_filter.mp hx
    obtain ⟨h,e⟩ := mem_filter.mp m
    have eq : place (p,b) x.2.2 = x := by rw [←e,←g];rfl
    exact ⟨x.2.2,mem_filter.mpr ⟨mem_univ _,by rw [eq];exact h⟩,eq⟩
  apply (card_le_mul_card_image_of_maps_to (s:=Z) (f:=fun x => x.2.1)
    (fun _ _ => mem_univ _) _ (fun b _ => sub b)).trans
  rw [card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
end Core


variable (A : Core s d r) (e : Ix s d ↪ F)
def openAt (l : Line F) (c : Centers F (Fiber s d)) (p : Point F) :=
  ∀ j, (cen l e c j).1 ≠ p

/-- Test expressed entirely in terms of one random draw. -/
def Hit (S : Finset (Vert F s d)) (l : Line F) (w : Draw F s d r) :=
  w.1.1 ≠ 0 ∧ ∃ j, cen l e w.1 j ∈ S ∧ ∃ v : I r → Vert F s d,
      (∀ i, v i ∈ S ∧ On l (v i).1 ∧ openAt e l w.1 (v i).1 ∧
        w.2 (loc (v i)) = ticket j i (v i).2.2) ∧
      Function.Injective (fun i => (v i).1)

variable [NeZero s]
def config (a : Line F → Draw F s d r) : Placement F (Vert F s d) d where
  π := Prod.fst
  internal := A.inside
  inside := by
    rintro E ⟨p,T,_,rfl⟩ x y hx hy
    exact congrArg (fun t : Site F s => t.1) ((Core.atBlock hx).1.trans (Core.atBlock hy).1.symm)
  free := A.no_internal
  valid l k := (a l).1.1 ≠ 0 ∧ ∃ j : Ix s d, idx j = k
  center l k := cen l e (a l).1 (Function.invFun idx k)
  unique := by
    rintro l _ _ ⟨nz,i,rfl⟩ ⟨_,j,rfl⟩ h
    rw [Function.leftInverse_invFun inj i,Function.leftInverse_invFun inj j] at h
    exact congrArg idx (cinj l e _ nz h)
  leaf l := openAt e l (a l).1
  lab l x := mark ((a l).2 (loc x)) x.2.2
  r := r
  x v := X v.2.2.1
  y v := Y v.2.2
  residues := by
    rintro E ⟨p,T,hT,rfl⟩
    obtain ⟨z,hz,sz,sep⟩ := A.sep _ hT
    refine ⟨z,hz,sz,?_⟩
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩ ne
    exact sep v hv w hw (fun h => ne (congrArg _ h))
  bounded := by
    intro l x _
    let i := ((a l).2 (loc x)).1
    change 1 ≤ (i.val:ℤ)+1 ∧ (i.val:ℤ)+1 ≤ (r:ℤ)
    have := i.isLt
    omega
  together := by
    rintro E ⟨p,T,_,rfl⟩ l
    let c := (a l).2 p
    refine ⟨pt c.1,horiz c,vert c,?_⟩
    rintro _ ⟨v,_,rfl⟩ _
    rfl

lemma apex (a : Line F → Draw F s d r) (l : Line F) (j : Ix s d) :
    (config A e a).center l (idx j) = cen l e (a l).1 j := by
  change cen l e (a l).1 (Function.invFun idx (idx j)) = _
  rw [Function.leftInverse_invFun inj j]

def finalGraph (a : Line F → Draw F s d r) : LooseRamsey.Family (Vert F s d) :=
  univ.filter fun T => T.card=r ∧ (config A e a).Edge (T : Set (Vert F s d))

lemma finalFree (a : Line F → Draw F s d r) :
    LooseRamsey.Free (finalGraph A e a) := by
  rintro E hE G hG H hH ⟨x,z,y,h⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp x
  obtain ⟨j,hj⟩ := card_eq_one.mp y
  obtain ⟨k,hk⟩ := card_eq_one.mp z
  apply (config A e a).triangle_free _ _ _ (mem_filter.mp hE).2.2
      (mem_filter.mp hG).2.2 (mem_filter.mp hH).2.2
  refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨k,?_⟩,?_⟩
  · rw [←coe_inter,hi,coe_singleton]
  · rw [←coe_inter,hj,coe_singleton]
  · rw [Set.inter_comm,←coe_inter,hk,coe_singleton]
  · rw [←coe_inter,←coe_inter,h,coe_empty]

lemma inner_clean (a : Line F → Draw F s d r) (S : Finset (Vert F s d))
    (h : LooseRamsey.Indept (finalGraph A e a) S) : A.Clean S := by
  intro T m
  apply h T
  refine mem_filter.mpr ⟨mem_univ _,?_,Or.inl m⟩
  obtain ⟨p,Y,hY,h'⟩ := m
  have eq : T = Y.image (place p) := coe_injective (by rw [coe_image,h'])
  rw [eq,card_image_of_injective _ (place_inj p),A.size _ hY]

lemma not_ind (r3 : 3 ≤ r) (a : Line F → Draw F s d r) (S : Finset (Vert F s d))
    (l : Line F) (h : Hit e S l (a l)) :
    ¬ LooseRamsey.Indept (finalGraph A e a) S := by
  obtain ⟨nz,j,cS,v,hv,injv⟩ := h
  let c := cen l e (a l).1 j
  let U := univ.image v
  let T := insert c U
  have distinct (i : I r) : c.1 ≠ (v i).1 := (hv i).2.2.1 j
  have nc : c ∉ U := by
    intro u
    obtain ⟨i,_,h⟩ := mem_image.mp u
    exact distinct i (congrArg Prod.fst h.symm)
  have shape : T.card = r := by
    have inj' : Function.Injective v := fun _ _ eq => injv (congrArg Prod.fst eq)
    unfold T
    rw [card_insert_of_notMem nc,show U.card = r-1 by
      unfold U; rw [card_image_of_injective _ inj',card_univ,Fintype.card_fin]]
    omega
  have casesT {x} (hx : x ∈ T) : x=c ∨ ∃ i, v i=x := by
    simpa [T,U] using hx
  have part (i) : (config A e a).lab l (v i) =
      mark (ticket j i (v i).2.2) (v i).2.2 := by
    change mark ((a l).2 (loc (v i))) _ = _
    rw [(hv i).2.2.2]
  have available (i) : (config A e a).leaf l ((config A e a).π (v i)) := (hv i).2.2.1
  have none : ¬ (config A e a).leaf l ((config A e a).π c) := fun h => h j rfl
  have placed : (config A e a).Placed l (idx j) (T : Set (Vert F s d)) := by
    refine ⟨⟨nz,j,rfl⟩,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      rcases casesT hx with rfl|⟨i,rfl⟩
      · exact site_on _ _
      exact (hv i).2.1
    · intro x y hx hy ne
      rcases casesT hx with h|⟨i,h⟩ <;> rcases casesT hy with g|⟨k,g⟩
      · exact (ne (h.trans g.symm)).elim
      · rw [h,←g]; exact distinct k
      · rw [←h,g];exact (distinct i).symm
      · subst x;subst y;exact fun t => ne (congrArg v (injv t))
    · rw [apex]; exact mem_insert_self _ _
    · intro x hx
      rw [apex]
      rcases casesT hx with h|⟨i,h⟩
      · rw [h];exact iff_of_false none (fun a => a rfl)
      rw [←h];exact iff_of_true (available i) (fun eq => distinct i (congrArg Prod.fst eq.symm))
    · intro x hx u
      rcases casesT hx with h|⟨i,h⟩
      · rw [h] at u;exact (none u).elim
      rw [←h,part];exact (right _ _ _).2
    · intro x y hx hy ne u w
      rcases casesT hx with h|⟨i,h⟩
      · rw [h] at u;exact (none u).elim
      rcases casesT hy with g|⟨k,g⟩
      · rw [g] at w;exact (none w).elim
      subst x;subst y
      rw [part,part]
      change pt (ticket j i (v i).2.2).1 ≠ pt (ticket j k (v k).2.2).1
      rw [(right _ _ _).1,(right _ _ _).1]
      intro eq
      apply ne;apply congrArg v;apply Fin.ext
      unfold pt at eq
      omega
  intro indep
  apply indep T (mem_filter.mpr ⟨mem_univ _,shape,Or.inr ⟨l,idx j,placed⟩⟩)
  intro x hx
  rcases casesT hx with h|⟨i,h⟩
  · rw [h];exact cS
  rw [←h];exact (hv i).1
end Higher
