module

public import LooseRamsey.SelectionCosts

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Completing the independence bound for loose cycles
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

def factor (l r : ℕ) := (l+1)*dyes r
def capacity (l r : ℕ) :=
  2*(factor l r*before l r) + 4*(factor l r*afterCount l r) +
    2*(factor l r*afterCount l r)*margin r l + 1

lemma advance_of_end
    {c : V → Fin r} {x z : Finset V → V}
    (pb : 0 < b) (nu : U.Nonempty) (s : Steps J U D E f r (b^2)) (inside : ∀ e ∈ E, e ⊆ S)
    (color : ∀ e ∈ E, Set.InjOn c (e : Set V))
    (a : Side J U E f x z r l t)
    (big : capacity l r * (b^2 * U.card) ≤ n)
    (many : 0 < t → capacity l r * (b^3*(E.image f).card) ≤ n)
    (count : n ≤ factor l r * (before l r * (b^2 * U.card) +
      4*waste (l*r) (threshold l r)*(E.image x).card)) :
    ∃ T ⊆ S, ∃ P : Advance J U D T r l b, ∀ v ∈ T, P.e v ∈ E ∧ f (P.e v) = P.p v := by
  let A := E.image x
  choose! q m tip using (fun v (i : v ∈ A) => mem_image.mp i)
  let p := fun v => f (q v)
  let y := fun v => z (q v)
  have inE (v) (i : v ∈ A) : v ∈ q v ∧ v ∉ U := by
    have j := a.tip.1 _ (m _ i)
    rw [tip _ i] at j
    exact j
  have matchP (v) (i : v ∈ A) (h : 0 < t) : Fits l t ∧ y v ∈ q v ∧ y v ∉ U ∧
      {p v,y v} ∈ J ∧ v ≠ y v ∧ ∀ j, Need l t j → ¬Reach J r l {p v,y v} v j := by
    have k := a.matching _ (m _ i) h
    rw [tip _ i] at k
    exact k
  have per (v) (i : v ∈ A) :
      ∃ F : Finset V, F.card ≤ l*costF l r ∧ v ∉ F ∧
        (0 < t → Guard J {p v,y v} v l t F) := by
    by_cases k : 0 < t
    · have j := matchP _ i k
      obtain ⟨F,u,h⟩ := guards j.1 j.2.2.2.2.2
      exact ⟨F,u,h.2.1,fun _ => h⟩
    exact ⟨∅,by simp [k]⟩
  choose! F cost miss cut using per
  obtain ⟨T,sub,sz,avoid⟩ := dodge (F:=F) (H:=q) A (l*costF l r+r)
    (fun _ i => (card_union_le _ _).trans (Nat.add_le_add (cost _ i) (s.size _ (m _ i))))
  have bound : n ≤ factor l r*before l r * (b^2*U.card) + factor l r*afterCount l r*T.card := by
    apply count.trans
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ sz) _)).trans
    exact le_of_eq (by unfold afterCount shades;ring)
  have grow : 2*(b^2*U.card) ≤ T.card :=
    (enough_space (d:=margin r l) (Y:=0) big (by simp) bound).1
  have few (k : 0 < t) : margin r l * b^3 * (T.image p).card ≤ T.card := by
    have eq : T.image p ⊆ E.image f :=
      image_subset_iff.mpr fun _ i => mem_image_of_mem _ (m _ (sub i))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card eq))).trans
      (enough_space big (many k) bound).2
  have ne (v) (i : v ∈ T) (w) (j : w ∈ T) (n : v≠w) : q v ≠ q w :=
    fun eq => n ((tip _ (sub i)).symm.trans ((congrArg x eq).trans (tip _ (sub j))))
  have pos (k : 0 < t) : Fits l t := by
    have n : A.Nonempty := by
        by_contra emp
        have r := not_nonempty_iff_eq_empty.mp emp
        have h := card_pos.mpr nu
        have zero := card_le_card sub
        rw [r,card_empty] at zero
        have : 0 < b^2*U.card := by positivity
        omega
    obtain ⟨v,i⟩ := n
    exact (matchP _ i k).1

  refine ⟨T,fun v i => inside _ (m _ (sub i)) (inE _ (sub i)).1,
    ⟨q,p,y,c,t,F,fun _ i => s.sub (m _ (sub i)),fun _ i => (inE _ (sub i)).2,
     fun _ i => (inE _ (sub i)).1,fun _ i => s.src _ (m _ (sub i)),
     fun _ i => s.inside _ (m _ (sub i)),fun _ i => s.only _ (m _ (sub i)),
     fun _ i => s.dis _ (m _ (sub i)),?_,?_,?_,?_,?_,?_,fun _ i => cost _ (sub i),
     fun _ i => miss _ (sub i),avoid,by rw [mul_assoc];exact grow⟩,
    fun _ i => ⟨m _ (sub i),rfl⟩⟩
  · intro v i w j d mem
    have k := a.color _ (m _ (sub i)) _ (m _ (sub j)) (by rw [tip _ (sub i)];exact mem)
    rw [tip _ (sub j),tip _ (sub i)] at k
    exact d k.symm
  · intro v i
    exact (color _ (m _ (sub i))).mono (fun _ k => (mem_sdiff.mp k).1)
  · intro v i w j d x hv hw _ y yv yw _
    exact s.unique _ (m _ (sub i)) _ (m _ (sub j)) (fun k => d (congrArg f k)) d y yv yw x hv hw
  · intro eq v i w j d u h hv hw o
    have a := (a.link _ (m _ (sub j)) _ (m _ (sub i)) (ne _ j _ i d.symm) u.symm h hw hv o).1 eq
    rw [tip _ (sub j)] at a
    exact a
  · intro k
    refine ⟨pos k,?_,?_,few k⟩
    · intro v i
      obtain ⟨_,a,c,d,_⟩ := matchP _ (sub i) k
      exact ⟨a,c,d,cut _ (sub i) k⟩
    intro v i w j d u h hv hw o
    exact (a.link _ (m _ (sub i)) _ (m _ (sub j)) (ne _ i _ j d) u h hv hw o).2 k
  exact fun k _ i => (matchP _ (sub i) k).2.2.2.2.1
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

lemma Side.less {x z : Finset V → V} (a : Side J U E f x z r l t) (s : F ⊆ E) :
    Side J U F f x z r l t :=
  ⟨a.tip.shrink s,fun _ i _ j => a.color _ (s i) _ (s j),
    fun _ i => a.matching _ (s i),fun _ i _ j => a.link _ (s i) _ (s j)⟩

lemma getEnd {x y z : Finset V → V} (rank : ∀ e ∈ J, e.card ≤ r)
    (rules : Rules J U D w l r A) (a : Steps J U D E f r (b^2))
    (sx : Side J U E f x z r l t) (sy : Side J U E f y z r l t)
    (alt : ∀ e ∈ E, x e ≠ y e ∨ ∃ S ⊆ e, Route J (f e) (x e) 2 S)
    (prune : F ⊆ E) (loss : E.card ≤ F.card + smallLoss l r*(b^2)*U.card)
    (clean : Clean F U f w l r A) :
    ∃ v, Side J U F f v z r l t ∧ E.card ≤ before l r * (b^2*U.card) +
        4*waste (l*r) (threshold l r)*(F.image v).card := by
  have s := a.shrink prune
  have d := distinct_ends rank rules s (sx.tip.shrink prune) (sy.tip.shrink prune)
    (fun _ i => alt _ (prune i)) clean
  obtain ⟨v,i,j,k⟩ : ∃ v, Side J U F f v z r l t ∧ (F.image x).card ≤ (F.image v).card ∧
      (F.image y).card ≤ (F.image v).card := by
    rcases le_total (F.image x).card (F.image y).card with m|m
    · exact ⟨_,sy.less prune,m,le_rfl⟩
    exact ⟨_,sx.less prune,le_rfl,m⟩
  have u := card_le_card (show F.image f ⊆ U from image_subset_iff.mpr s.inside)
  refine ⟨v,i,loss.trans ?_⟩
  apply (Nat.add_le_add_right d _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ j) (Nat.mul_le_mul_right _ k)))) _).trans
  exact le_of_eq (by unfold before;ring)

lemma run (mo : Model H J r l) (hr : 3 ≤ r) (pb : 0 < b) (nu : U.Nonempty)
    (rules : Rules J U D w l r (Allowed U w φ M₀ g l r))
    (choose : ∀ e ∈ H, Choose J r l (τ e) (f e) e)
    (p : ∀ e ∈ E, e ∈ H ∧ available S U Q f e)
    (h : Many J U E f τ r l b (quota l r (capacity l r)))
    (big : capacity l r*b^2*U.card ≤ E.card)
    (dq : D ⊆ Q)
    (prune : ∀ E : Family V, ∀ f, Steps J U D E f r (b^2) → (∀ e ∈ E, Disjoint e Q) →
      ∃ F ⊆ E, E.card ≤ F.card + smallLoss l r * b^2 * U.card ∧
        Clean F U f w l r (Regular U w φ M₀ g)) :
    ∃ T ⊆ S, ∃ P : Advance J U D T r l b, ∃ F,
      (∀ v ∈ T, P.e v ∈ F ∧ f (P.e v) = P.p v) ∧ Clean F U f w l r (Regular U w φ M₀ g) := by
  have ne : E.Nonempty := by
    have := card_pos.mpr nu
    have p : 0 < capacity l r := Nat.succ_pos _
    exact card_pos.mp (lt_of_lt_of_le (by positivity) big)
  obtain ⟨F,s,size,st,t,a,low,data,again⟩ := grouped mo ne choose p h
  obtain ⟨G,k,sz,c,x,y,z,col,px,py,alt⟩ := tint hr st a data again
  have step : Steps J U D G f r (b^2) := by
    have d := st.shrink k
    exact ⟨d.sub,d.size,fun _ i => (d.dis _ i).mono_right dq,d.src,d.inside,d.only,d.unique,d.cap⟩
  obtain ⟨B,sub,loss,cl⟩ := prune G f step (st.shrink k).dis
  obtain ⟨v,good,count⟩ := getEnd mo.size rules step px py alt sub loss (allowed_clean (step.shrink sub) cl)
  have many (u : 0 < t) : capacity l r * (b^3*(B.image f).card) ≤ E.card := by
    have pow : power t=3 := ite_eq_right (Nat.ne_of_gt u)
    rw [pow] at low
    rw [←mul_assoc]
    apply le_trans _ (low.trans (card_le_card s))
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
      (card_le_card (image_mono _ (sub.trans k)))
  have n : E.card ≤ factor l r * G.card := by
    apply (size.trans (Nat.mul_le_mul_left _ sz)).trans
    exact le_of_eq (by unfold factor;ring)
  rw [mul_assoc] at big
  obtain ⟨T,w,P,q⟩ := advance_of_end pb nu (step.shrink sub)
    (fun _ j => (p _ (s (k (sub j)))).2.1) (fun _ j => col _ (sub j)) good big many
    (n.trans (Nat.mul_le_mul_left _ count))
  exact ⟨T,w,P,B,q,cl⟩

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

def charge (r l : ℕ) := fees l r (capacity l r)

lemma ratio_pos (l r : ℕ) : 0 < ratio l r := by
  unfold ratio keep;positivity

lemma baseline (r l : ℕ) : ratio l r ≤ charge r l := by
  unfold charge fees layerCost
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem layer_method (hr : 3 ≤ r) (hl : 4 ≤ l) : LayerMethod r l (charge r l) := by
  intro V _ _ _ H J b g S mo pb rg ctrl
  choose! f τ pickStart using (fun e (i : e ∈ H) => starts mo hl i)
  let valid := fun h (U : Finset V) => U.Nonempty ∧ g+2*h < l ∧ Valid J S U r l g h b
  refine ⟨⟨f,fun _ i => (pickStart _ i).1,valid,?_,?_,?_⟩⟩
  · intro U s n _ base
    have small : g < l := rg.elim (fun e => by omega) (fun h => h.2.1)
    exact ⟨n,by omega,roots hl rg mo.avoid s base⟩
  · rintro h U ⟨n,k,I,i,d,D,w,path,φ,M,O⟩
    obtain ⟨W,Z,s,_,z,c,_⟩ := O.block ctrl k hr mo.size n
    exact ⟨W,Z,s,c.trans (Nat.mul_le_mul_right _ (baseline r l)),z⟩
  rintro h U ⟨n,k,I,i,d,D,w,path,φ,M,O⟩ _ _ top R sub _
  obtain ⟨W,Z,s,nw,z,c,sz⟩ := O.block ctrl k hr mo.size n
  obtain ⟨Q,q,dq,qs,pr⟩ := O.prune_core (B:=b^2) ctrl hr top pb mo.size
  have cap : 0 < capacity l r := Nat.succ_pos _
  rcases pick (S:=R) mo hl pb cap pickStart s nw c z sz q qs with a|⟨E,p,m,u⟩
  · exact .inl a
  obtain ⟨T,st,P,F,sel,clean⟩ := run mo hr pb n (O.rules hr hl top) pickStart p m u dq pr
  refine .inr ⟨T,st,P.grows,?_⟩
  intro a
  have step : g+2*(h+1) < l := by omega
  have t : T.Nonempty := card_pos.mp (lt_of_lt_of_le (by have := card_pos.mpr n;positivity) P.grows)
  exact ⟨t,step,P.extend O mo.avoid hl rg step pb mo.size (st.trans sub) sel clean⟩

theorem upper_independence (r l : ℕ) (hr : 3 ≤ r) (hl : 4 ≤ l) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      Rank H r → ¬HasLoose H l → ∃ I, Indept H I ∧
        c*(Fintype.card V:ℝ)^((1:ℝ)-1/l) ≤ I.card := by
  have c := lt_of_lt_of_le (ratio_pos l r) (baseline r l)
  exact independence r l _ hr hl (by exact Nat.add_pos_left c _)
    (layer_estimate r l _ hl c (layer_method hr hl))
end LooseRamsey.Cyc
