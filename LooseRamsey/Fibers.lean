module

public import LooseRamsey.Structure
public import LooseRamsey.Grid

@[expose] public section

set_option synthInstance.maxSize 512
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Prescribed labels and the two translations in a copy -/

noncomputable section
open Finset Real
open scoped Classical
namespace Higher
variable {s d r : ℕ}

abbrev Ix (s d : ℕ) := W s d × (Bool → U s d)
abbrev I (r : ℕ) := Fin (r-1)
abbrev Shift (s d r : ℕ) := Bool → (Fin d → Fin ((r+1)*s)) × Fin ((r*d+2)*s^2)
abbrev gamma (r d : ℕ) := ((r+1)^d*(r*d+2))^2
abbrev mult (r d : ℕ) := r*(gamma r d + cost r)
abbrev bound (s d r : ℕ) := mult r d * pop s d * s^4
abbrev number (s d : ℕ) := (pop s d)^2 * s^4

lemma cardIx : Fintype.card (Ix s d) = number s d := by
  rw [Fintype.card_prod,cardW,Fintype.card_fun,cardU,Fintype.card_bool]
  unfold number pop;ring
lemma cardShift : Fintype.card (Shift s d r) = gamma r d * pop s d * s^4 := by
  simp only [Shift,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    gamma,pop,mul_pow]
  ring

def X (u : U s d) : Vec d := fun j => (u j).val
def Y (w : U s d × Fin (s^2)) : ℤ := w.2.val
def idx (j : Ix s d) : Seed d := fun b => ⟨X (j.1 b).1,Y (j.1 b),X (j.2 b)⟩
lemma xinj : Function.Injective (X (s:=s) (d:=d)) := by
  intro u v h
  funext i;apply Fin.ext
  exact_mod_cast (show ((u i).val:ℤ) = (v i).val from congrFun h i)
lemma winj {u v : U s d × Fin (s^2)} (a : X u.1 = X v.1) (b : Y u = Y v) : u = v := by
  refine Prod.ext (xinj a) (Fin.ext ?_)
  unfold Y at b;exact_mod_cast b
lemma inj : Function.Injective (idx (s:=s) (d:=d)) := by
  intro u v h
  exact Prod.ext (funext fun b => winj (congrArg Axis.Seed.x (congrFun h b))
    (congrArg Axis.Seed.y (congrFun h b)))
    (funext fun b => xinj (congrArg Axis.Seed.u (congrFun h b)))

def pt (i : I r) : ℤ := i.val + 1
def mark (i : ℤ) (t : Shift s d r) (w : W s d) : Label d :=
  ⟨i, fun b k => ((t b).1 k).val - (s:ℤ) + X (w b).1 k,
    fun b => (t b).2.val - (s:ℤ)^2 + Y (w b)⟩

lemma mark_sep (i : ℤ) (t : Shift s d r) (v w : W s d) (b : Bool)
    (key : row b v = row b w) (ne : height b v ≠ height b w) :
    Separated (mark i t v) (mark i t w) b := by
  refine ⟨rfl,?_,?_⟩
  · unfold row at key
    simp [mark,key]
  · intro eq
    have h : Y (v b) = Y (w b) := add_left_cancel eq
    unfold Y at h
    exact ne (Fin.ext (by exact_mod_cast h))
lemma inBox {w t a i n : ℕ} (hw : w < n) (ht : t < n)
    (ha : a ≤ n) (hi : i+1 ≤ r-1) :
    ∃ b : Fin ((r+1)*n), (b.val : ℤ) - n + t = (w:ℤ) + ((i:ℤ)+1)*a := by
  have h : (i+1)*a ≤ (r-1)*n := Nat.mul_le_mul hi ha
  have m := Nat.sub_mul r 1 n
  rw [one_mul] at m
  have h' : w+(i+1)*a+n-t < (r+1)*n := by
    have hn := Nat.le_mul_of_pos_left n (show 0 < r by omega)
    rw [add_mul r 1,one_mul]; omega
  refine ⟨⟨_,h'⟩,?_⟩
  simp only
  push_cast [show t ≤ w+(i+1)*a+n by omega]
  ring

lemma inHeight {w t a i n : ℕ} (hw : w < n) (ht : t < n)
    (ha : a ≤ d*n) (hi : i+1 ≤ r-1) :
    ∃ b : Fin ((r*d+2)*n), (b.val:ℤ) - n + t = (w:ℤ) + ((i:ℤ)+1)*a := by
  have h := Nat.mul_le_mul (show i+1 ≤ r by omega) ha
  rw [←mul_assoc] at h
  have h' : w+(i+1)*a+n-t < (r*d+2)*n := by rw [add_mul (r*d) 2];omega
  refine ⟨⟨_,h'⟩,?_⟩
  simp only
  push_cast [show t ≤ w+(i+1)*a+n by omega]
  ring


lemma tickets (j : Ix s d) (i : I r) (w : W s d) :
    ∃ t : Shift s d r, Inc (idx j) (mark (pt i) t w) := by
  have hor (b : Bool) (k : Fin d) :=
    inBox ((j.1 b).1 k).isLt ((w b).1 k).isLt (j.2 b k).isLt.le i.isLt
  choose x ex using hor
  let a (b : Bool) := ∑ k, (j.2 b k).val^2
  have aa (b : Bool) : a b ≤ d*s^2 := by
    apply (sum_le_sum (s:=univ) (fun k _ => Nat.pow_le_pow_left (j.2 b k).isLt.le 2)).trans
    simp
  have vert (b : Bool) := inHeight (j.1 b).2.isLt (w b).2.isLt (aa b) i.isLt
  choose y ey using vert
  have h (b : Bool) : norm2 (X (j.2 b)) = (a b:ℤ) := by simp [a,norm2,X]
  refine ⟨fun b => (x b,y b),fun b => ⟨fun k => ?_,?_⟩⟩
  · dsimp [Label.axis,mark,pt,idx,X]
    simpa using ex b k
  · dsimp [Label.axis,mark,pt,idx,Y]
    rw [h];simpa using ey b

def ticket (j : Ix s d) (i : I r) (w : W s d) : Shift s d r :=
  (tickets j i w).choose
theorem right (j : Ix s d) (i : I r) (w : W s d) :
    Inc (idx j) (mark (pt i) (ticket j i w) w) := (tickets j i w).choose_spec
theorem ticket_inj (j : Ix s d) (i : I r) : Function.Injective (ticket j i) := by
  intro v w h
  have a := right j i v
  rw [h] at a
  have b := right j i w
  funext k
  apply winj
  · funext u;exact add_left_cancel (((a k).1 u).trans ((b k).1 u).symm)
  · exact add_left_cancel ((a k).2.trans (b k).2.symm)

end Higher
end

/-! # Fibers and external edges -/

open Finset
open scoped Classical
noncomputable section
namespace Higher

open Directions
abbrev Fiber (s d : ℕ) := Fin (s^4) × W s d
abbrev Vert (F : Type) (s d : ℕ) := Point F × Fiber s d
abbrev Site (F : Type) (s : ℕ) := Point F × Fin (s^4)
abbrev Seat (s d n : ℕ) := Fin n × Fiber s d
abbrev DrawCenters (s d n : ℕ) := Ix s d → Seat s d n
abbrev Paint (s d r : ℕ) := Option (I r) × (Fin (s^4) → Shift s d r)
abbrev Palette (F : Type) (s d r : ℕ) := Point F → Paint s d r
abbrev Draw (F : Type) (s d r n : ℕ) := DrawCenters s d n × Palette F s d r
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
    (S.filter fun x => x.1 = p).card ≤ cost r * pop s d * s^4 := by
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
end Core


variable {n : ℕ} (e : F ↪ Ix s d × Fin n)

def address (x : Vert F s d) := (e x.1.1).1
def seat (x : Vert F s d) : Seat s d n := ((e x.1.1).2,x.2)

lemma seat_inj {x y : Vert F s d} {l : Line F} (hx : On l x.1) (hy : On l y.1)
    (j : address e x = address e y) (a : seat e x = seat e y) : x = y := by
  have eq : x.1.1 = y.1.1 := e.injective (Prod.ext j (Prod.mk.inj a).1)
  exact Prod.ext (Classical.byContradiction fun ne => fst_ne hx hy ne eq) (Prod.mk.inj a).2

/-- Zero is represented by none. In each class a seat is drawn, with
unused seats treated as a failed draw. -/
def selected (g : DrawCenters s d n) (x : Vert F s d) := g (address e x) = seat e x
def centerAt (w : Draw F s d r n) (x : Vert F s d) :=
  selected e w.1 x ∧ (w.2 x.1).1 = none
def supplies (u : Paint s d r) (j : Ix s d) (i : I r) (v : Fiber s d) :=
  u.1 = some i ∧ u.2 v.1 = ticket j i v.2

def Hit (S : Finset (Vert F s d)) (l : Line F) (w : Draw F s d r n) :=
  ∃ x ∈ S, On l x.1 ∧ centerAt e w x ∧
    ∀ i : I r, ∃ v ∈ S, On l v.1 ∧ supplies (w.2 v.1) (address e x) i v.2

def centerFor (w : Draw F s d r n) (l : Line F) (k : Seed d) (x : Vert F s d) :=
  On l x.1 ∧ centerAt e w x ∧ idx (address e x) = k

variable [NeZero s]
def apex (w : Draw F s d r n) (l : Line F) (k : Seed d) : Vert F s d :=
  if h : ∃ x, centerFor e w l k x then h.choose else Classical.arbitrary _

lemma apex_eq {w : Draw F s d r n} {l : Line F} {k : Seed d} {x : Vert F s d}
    (h : centerFor e w l k x) : apex e w l k = x := by
  have m : ∃ x, centerFor e w l k x := ⟨x,h⟩
  have h' := m.choose_spec
  have eq := inj (h'.2.2.trans h.2.2.symm)
  rw [apex,dite_eq_left m]
  apply seat_inj e h'.1 h.1 eq
  exact h'.2.1.1.symm.trans ((congrArg w.1 eq).trans h.2.1.1)

variable (A : Core s d r)
def config (a : Line F → Draw F s d r n) : Placement F (Vert F s d) d where
  π := Prod.fst
  internal := A.inside
  inside := by
    rintro E ⟨p,T,_,rfl⟩ x y hx hy
    exact congrArg (fun t : Site F s => t.1) ((Core.atBlock hx).1.trans (Core.atBlock hy).1.symm)
  free := A.no_internal
  valid l k := ∃ x, centerFor e (a l) l k x
  center l k := apex e (a l) l k
  unique := by
    rintro l k j ⟨x,hx⟩ ⟨y,hy⟩ h
    rw [apex_eq e hx,apex_eq e hy] at h
    change x.1 = y.1 at h
    exact hx.2.2.symm.trans ((congrArg (fun p : Point F => idx (e p.1).1) h).trans hy.2.2)
  leaf l p := ((a l).2 p).1 ≠ none
  lab l x := mark (Option.elim ((a l).2 x.1).1 0 pt) (((a l).2 x.1).2 x.2.1) x.2.2
  compatible := by
    rintro E ⟨p,T,hT,rfl⟩ _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩ ne l _
    obtain ⟨b,h⟩ := A.sep _ hT
    obtain ⟨eq,diff⟩ := h v hv w hw (fun eq => ne (congrArg _ eq))
    exact ⟨b,mark_sep _ _ v w b eq diff⟩

def finalGraph (a : Line F → Draw F s d r n) : LooseRamsey.Family (Vert F s d) :=
  univ.filter fun T => T.card=r ∧ (config e A a).Edge (T : Set (Vert F s d))

lemma finalFree (a : Line F → Draw F s d r n) :
    LooseRamsey.Free (finalGraph e A a) := by
  rintro E hE G hG H hH ⟨x,z,y,h⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp x
  obtain ⟨j,hj⟩ := card_eq_one.mp y
  obtain ⟨k,hk⟩ := card_eq_one.mp z
  apply (config e A a).triangle_free _ _ _ (mem_filter.mp hE).2.2
      (mem_filter.mp hG).2.2 (mem_filter.mp hH).2.2
  refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨k,?_⟩,?_⟩
  · rw [←coe_inter,hi,coe_singleton]
  · rw [←coe_inter,hj,coe_singleton]
  · rw [Set.inter_comm,←coe_inter,hk,coe_singleton]
  · rw [←coe_inter,←coe_inter,h,coe_empty]

lemma inner_clean (a : Line F → Draw F s d r n) (S : Finset (Vert F s d))
    (h : LooseRamsey.Indept (finalGraph e A a) S) : A.Clean S := by
  intro T m
  apply h T
  refine mem_filter.mpr ⟨mem_univ _,?_,Or.inl m⟩
  obtain ⟨p,Y,hY,h'⟩ := m
  have eq : T = Y.image (place p) := coe_injective (by rw [coe_image,h'])
  rw [eq,card_image_of_injective _ (place_inj p),A.size _ hY]

lemma not_ind (r3 : 3 ≤ r) (a : Line F → Draw F s d r n) (S : Finset (Vert F s d))
    (l : Line F) (h : Hit e S l (a l)) :
    ¬ LooseRamsey.Indept (finalGraph e A a) S := by
  obtain ⟨c,cS,cl,cc,hits⟩ := h
  choose v hv on good using hits
  let j := address e c
  have valid : centerFor e (a l) l (idx j) c := ⟨cl,cc,rfl⟩
  have cen : (config e A a).center l (idx j) = c := apex_eq e valid
  have distinct (i : I r) : c.1 ≠ (v i).1 := by
    intro eq
    have z := cc.2
    rw [eq,(good i).1] at z
    contradiction
  have injv : Function.Injective (fun i => (v i).1) := by
    intro i k eq
    have z := (good i).1
    rw [show (v i).1 = (v k).1 from eq, (good k).1] at z
    exact (Option.some.inj z).symm
  let U := univ.image v
  let T := insert c U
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
  have part (i) : (config e A a).lab l (v i) = mark (pt i) (ticket j i (v i).2.2) (v i).2.2 := by
    change mark (Option.elim ((a l).2 (v i).1).1 0 pt) (((a l).2 (v i).1).2 (v i).2.1) _ = _
    rw [(good i).1,(good i).2]; rfl
  have available (i) : (config e A a).leaf l ((config e A a).π (v i)) := by
    change ((a l).2 (v i).1).1 ≠ none
    rw [(good i).1];simp
  have none : ¬ (config e A a).leaf l ((config e A a).π c) := fun h => h cc.2
  have placed : (config e A a).Placed l (idx j) (T : Set (Vert F s d)) := by
    refine ⟨⟨c,valid⟩,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      rcases casesT hx with rfl|⟨i,rfl⟩
      · exact cl
      exact on i
    · intro x y hx hy ne
      rcases casesT hx with h|⟨i,h⟩ <;> rcases casesT hy with g|⟨k,g⟩
      · exact (ne (h.trans g.symm)).elim
      · rw [h,←g]; exact distinct k
      · rw [←h,g];exact (distinct i).symm
      · subst x;subst y;exact fun t => ne (congrArg v (injv t))
    · rw [cen]; exact mem_insert_self _ _
    · intro x hx
      rw [cen]
      rcases casesT hx with h|⟨i,h⟩
      · rw [h];exact iff_of_false none (fun a => a rfl)
      rw [←h];exact iff_of_true (available i) (fun eq => distinct i (congrArg Prod.fst eq.symm))
    · intro x hx u
      rcases casesT hx with h|⟨i,h⟩
      · rw [h] at u;exact (none u).elim
      rw [←h,part];exact right _ _ _
    · intro x y hx hy ne u w
      rcases casesT hx with h|⟨i,h⟩
      · rw [h] at u;exact (none u).elim
      rcases casesT hy with g|⟨k,g⟩
      · rw [g] at w;exact (none w).elim
      subst x;subst y
      rw [part,part]
      change pt i ≠ pt k
      intro eq
      apply ne;apply congrArg v;apply Fin.ext
      unfold pt at eq
      omega
  intro indep
  apply indep T (mem_filter.mpr ⟨mem_univ _,shape,Or.inr ⟨l,idx j,placed⟩⟩)
  intro x hx
  rcases casesT hx with h|⟨i,h⟩
  · rw [h];exact cS
  rw [←h];exact hv i
end Higher
