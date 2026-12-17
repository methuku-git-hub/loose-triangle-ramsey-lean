module

public import LooseRamsey.Missing
public import LooseRamsey.Block
public import LooseRamsey.ColorDraw
public import LooseRamsey.Pack
public import LooseRamsey.ReduceCycle

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Counting layers in the two directions
-/

open Finset
open scoped Classical
noncomputable section

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {g : ℕ} {v x y z : V} {Q R : Finset V}

def Range (l g : ℕ) : Prop :=
  3 ≤ g ∧ g < l ∧ l/2 ≤ g ∧ (l%2 = 1 → g%2 = 1 → l/2+2 ≤ g)

def Roots (J : Family V) (r l g : ℕ) (U : Finset V) : Prop :=
  ∃ (D : Finset V) (head : V → V), Disjoint D U ∧ D.card ≤ 10*r*l*U.card ∧
    (∀ x ∈ U, head x ∈ D ∧ {x,head x} ∈ J) ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → head x ≠ head y → Ban J D x y (l-g)

/-- The short route can be fixed before the colouring in both counts.
In the first count it has the same length as the route to be chosen later. -/
def Back (J : Family V) (r l m n : ℕ) (x v : V) : Prop :=
  ∃ (z : V) (R : Finset V), x ≠ z ∧ {x,z} ∈ J ∧ Route J x v m R ∧ z ∈ R ∧
    Reach J r l {x,z} v n

lemma back_join (sz : ∀ e ∈ J, e.card ≤ r) (hc : NoCycle J l)
    (h : m+n < l) (kn : 2 ≤ n)
    (p : Route J x v m R) (q : Route J x y (l-(m+n)) Q)
    (s : Only Q R x) (qz : z ∉ Q) (rz : z ∉ R) (w : Reach J r l {y,z} v n) : False := by
  have a := q.rev.join p s
  let Z := (Q ∪ R) \ {y,v}
  have zy : Disjoint ({y,z} : Finset V) Z := by
    refine disjoint_left.mpr ?_
    intro u hu hz
    rcases mem_insert.mp hu with rfl|k
    · exact (mem_sdiff.mp hz).2 (mem_insert_self _ _)
    have eq := mem_singleton.mp k
    subst u
    exact (mem_union.mp (mem_sdiff.mp hz).1).elim qz rz
  have cap : Z.card ≤ 100*r*l := by
    apply (card_le_card sdiff_subset).trans
    apply (a.size sz).trans
    rw [Nat.mul_assoc 100,Nat.mul_comm r]
    exact (Nat.mul_le_mul_right _ (by omega : l-(m+n)+m ≤ l)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨T,d,u⟩ := w _ cap zy (by simp [Z])
  refine hc.two a (u y (mem_insert_self _ _)) (by have := p.pos;omega) kn (by omega) ?_
  intro i hi k
  by_contra! o
  exact disjoint_left.mp d k (mem_sdiff.mpr ⟨hi,by simp [o.1,o.2]⟩)

lemma back_roots (sz : ∀ e ∈ J, e.card ≤ r) (hc : NoCycle J l)
    (h : m+n < l) (kn : 2 ≤ n) (edges : ∀ x ∈ S, Back J r l m n x v) :
    ∃ U, U ⊆ S ∧ Roots J r l (m+n) U ∧ S.card ≤ U.card * 3^(l*r) := by
  let : Nonempty V := ⟨v⟩
  unfold Back at edges
  choose! f B props using edges
  let color (x y : V) : Fin 3 := if y=x then 0 else if y=f x then 1 else 2
  have bound (x) (hx : x ∈ S) : (B x).card ≤ l*r :=
    ((props x hx).2.2.1.size sz).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨c,count⟩ := Draw.thin S B color _ bound
  rw [Fintype.card_fin] at count
  let U := S.filter fun x => Draw.event (B x) (color x) c
  let D := U.biUnion fun x => (B x).erase x
  have st : U ⊆ S := filter_subset _ _
  have cp (x) (hx : x ∈ U) (a) (ha : a ∈ B x) : c a = color x a :=
    (mem_filter.mp hx).2 a ha
  have ux (x) (hx : x ∈ U) : c x = 0 := by
    simpa [color] using cp x hx _ (props x (st hx)).2.2.1.src
  have cy (x) (hx : x ∈ U) : c (f x) = 1 := by
    have m := props x (st hx)
    simpa [color,m.1.symm] using cp x hx _ m.2.2.2.1
  have inside (x) (hx : x ∈ U) (a) (ha : a ∈ B x) (ne : a ≠ x) : a ∈ D :=
    mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨ne,ha⟩⟩
  have fd (x) (hx : x ∈ U) : f x ∈ D :=
    inside x hx _ (props x (st hx)).2.2.2.1 (props x (st hx)).1.symm
  refine ⟨U,st,⟨D,f,?_,?_,fun x hx => ⟨fd _ hx,(props x (st hx)).2.1⟩,?_⟩,count⟩
  · refine disjoint_left.mpr ?_
    intro y d hy
    obtain ⟨x,hx,hyx⟩ := mem_biUnion.mp d
    obtain ⟨ne,m⟩ := mem_erase.mp hyx
    have a := cp x hx y m
    rw [ux y hy] at a
    unfold color at a
    split_ifs at a <;> contradiction
  · apply (total U (fun x => (B x).erase x) (fun i hi =>
        (card_le_card (erase_subset _ _)).trans (bound i (st hi)))).trans
    rw [mul_comm U.card,mul_comm l,mul_assoc 10]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  intro x hx y hy _ diff Q q d
  have p := props x (st hx)
  refine back_join sz hc h kn p.2.2.1 q ?_ (fun i => disjoint_left.mp d i (fd y hy))
    ?_ (props y (st hy)).2.2.2.2
  · intro i hi hb
    by_contra ne
    exact disjoint_left.mp d hi (inside _ hx i hb ne)
  intro m
  have e := cp x hx _ m
  rw [cy _ hy] at e
  unfold color at e
  split_ifs at e <;> first | omega | exact diff (by symm;assumption)

end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {b g C : ℕ} {x v : V}

def region (J : Family V) (r l g : ℕ) (x : V) :=
  univ.filter (Back J r l (g/2) (g-g/2) x)

def Quiet (J : Family V) (r l b : ℕ) (S : Finset V) :=
  ∀ g, Range l g → ∀ U, U ⊆ S → Roots J r l g U → U.card < b^g

def loss (r l : ℕ) := 4*l*3^(l*r)

def Controlled (J : Family V) (r l b : ℕ) (S : Finset V) :=
  ∀ g, (g < l → Range l g) → ∀ x ∈ S, (region J r l g x).card ≤ loss r l * b^g

lemma count_back (sz : ∀ e ∈ J, e.card ≤ r) (hc : NoCycle J l)
    (quiet : Quiet J r l b S) (g : ℕ) (hg : Range l g) (v : V) :
    (S.filter fun x => v ∈ region J r l g x).card ≤ 3^(l*r)*b^g := by
  have a := hg.1
  have j := hg.2.1
  obtain ⟨U,sub,rt,ct⟩ := back_roots sz hc (v:=v)
    (by omega : g/2+(g-g/2) < l) (by omega)
    (S:=S.filter fun x => v ∈ region J r l g x)
    (fun x h => (mem_filter.mp (mem_filter.mp h).2).2)
  rw [Nat.add_sub_of_le (by omega : g/2 ≤ g)] at rt
  rw [mul_comm]
  exact ct.trans (Nat.mul_le_mul_right _ (quiet g hg U (sub.trans (filter_subset _ _)) rt).le)

lemma markov (F : V → Finset V) (S : Finset V) (M C : ℕ) (pm : 0 < M)
    (bound : ∀ v, (S.filter fun x => v ∈ F x).card ≤ M) :
    C*(S.filter fun x => C*M < (F x).card).card ≤ Fintype.card V := by
  let B := S.filter fun x => C*M < (F x).card
  apply Nat.le_of_mul_le_mul_right _ pm
  change C*B.card*M ≤ _
  calc
    _ = ∑ _ ∈ B, C*M := by simp [mul_left_comm,mul_assoc]
    _ ≤ ∑ x ∈ B, (F x).card := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ x ∈ S, (F x).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ v, (S.filter fun x => v ∈ F x).card := by
      simp_rw [show ∀ w, (S.filter fun x => w ∈ F x).card =
        ∑ x ∈ S, if w ∈ F x then 1 else (0:ℕ) by intro; simp]
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : V, M := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

/-- Simultaneously bound all the two-length incidences on one set. -/
theorem opposite (hl : 4 ≤ l) (pb : 0 < b) (nb : Fintype.card V ≤ b^l)
    (sz : ∀ e ∈ J, e.card ≤ r) (hc : NoCycle J l) (quiet : Quiet J r l b S) :
    ∃ T, T ⊆ S ∧ 4*S.card ≤ 4*T.card + Fintype.card V ∧ Controlled J r l b T := by
  let bad := fun g => S.filter fun x => loss r l*b^g < (region J r l g x).card
  let I := (range l).filter (Range l)
  let A := I.biUnion bad
  have m (g) (h : g ∈ I) : (4*l)*(bad g).card ≤ Fintype.card V := by
    simpa only [bad,loss,Nat.mul_assoc] using markov (region J r l g) S (3^(l*r)*b^g) (4*l)
      (by positivity) (count_back sz hc quiet g (mem_filter.mp h).2)
  have wr : 4*A.card ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < l)
    calc
      _ = 4*l*A.card := by ring
      _ ≤ 4*l*∑ g ∈ I, (bad g).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ g ∈ I, 4*l*(bad g).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ I, Fintype.card V := sum_le_sum m
      _ = I.card*Fintype.card V := by simp
      _ ≤ l * Fintype.card V := Nat.mul_le_mul_right _ (by simpa [I] using
        (card_filter_le (range l) (Range l)))
  refine ⟨S \ A,sdiff_subset,?_,?_⟩
  · have e : S.card ≤ (S \ A).card + A.card := card_le_card_sdiff_add_card
    omega
  intro g good x hx
  by_cases h : g < l
  · by_contra! t
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr h,good h⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,t⟩⟩)
  exact (card_le_univ _).trans (nb.trans ((Nat.pow_le_pow_right pb (by omega : l ≤ g)).trans
    (Nat.le_mul_of_pos_left _ (by unfold loss;positivity))))

lemma A_count (control : Controlled J r l b S) (h : x ∈ S) (i : ℕ)
    (hi : 0 < i) (ge : l ≤ 4*i+5) (z : V) (ne : x ≠ z) (pair : {x,z} ∈ J)
    (w : Reach J r l {x,z} v (i+1)) :
    ∃ A, A = region J r l (2*i+2) x ∧ v ∈ A ∧ A.card ≤ loss r l*b^(2*i+2) := by
  obtain ⟨R,_,p⟩ := w ∅ (by simp) (by simp) (by simp)
  refine ⟨_,rfl,?_,control _ (by unfold Range;omega) x h⟩
  apply mem_filter.mpr
  rw [show (2*i+2)/2 = i+1 by omega,show 2*i+2-(i+1)=i+1 by omega]
  exact ⟨mem_univ _,z,R,ne,pair,p _ (by simp),(p z (by simp)).src,w⟩

lemma B_count (control : Controlled J r l b S) (h : x ∈ S) (i : ℕ)
    (hi : 0 < i) (ge : l ≤ 4*i) (z : V) (ne : x ≠ z) (pair : {x,z} ∈ J)
    (p : Route J x v i U) (hz : z ∈ U) (w : Reach J r l {x,z} v (i+1)) :
    ∃ A, A = region J r l (2*i+1) x ∧ v ∈ A ∧ A.card ≤ loss r l*b^(2*i+1) := by
  refine ⟨_,rfl,?_,control _ (by unfold Range;omega) x h⟩
  apply mem_filter.mpr
  rw [show (2*i+1)/2 = i by omega,show 2*i+1-i=i+1 by omega]
  exact ⟨mem_univ _,z,U,ne,pair,p,hz,w⟩

end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

open Real
def Estimate (r l C : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G J : Family V) (b t : ℕ),
    Model G J r l → Bounded G t → 0 < b → Fintype.card V ≤ b^l →
    Fintype.card V ≤ C*b*t

lemma root (n l : ℕ) (hl : 0 < l) (hn : 0 < n) :
    ∃ b : ℕ, 0 < b ∧ n ≤ b^l ∧ (b:ℝ) ≤ 2*(n:ℝ)^((1:ℝ)/l) := by
  let x := (n:ℝ)^((1:ℝ)/l)
  have one : 1 ≤ x := one_le_rpow (by exact_mod_cast hn) (by positivity)
  let b := ⌈x⌉₊
  have u : x ≤ (b:ℝ) := Nat.le_ceil _
  have t : (b:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
  have sz := pow_le_pow_left₀ (by linarith : 0 ≤ x) u l
  unfold x at sz
  rw [←rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    one_div_mul_cancel (by positivity : (l:ℝ) ≠ 0),rpow_one] at sz
  exact ⟨b,by exact_mod_cast (show (0:ℝ) < b by linarith),by exact_mod_cast sz,by linarith⟩

theorem independence (r l C : ℕ) (hr : 3 ≤ r) (hl : 4 ≤ l) (pc : 0 < C)
    (est : Estimate r l C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      Rank H r → ¬HasLoose H l → ∃ I, Indept H I ∧
        c*(Fintype.card V:ℝ)^((1:ℝ)-1/l) ≤ I.card := by
  refine ⟨1/(2*C),by positivity,?_⟩
  intro V _ _ H rank avoid
  have emp : Indept H ∅ := by
    intro e m h
    have t := card_le_card h
    have := (rank _ m).1
    rw [card_empty] at t
    omega
  obtain ⟨I,s,max⟩ := exists_max_image (univ.filter (Indept H)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,emp⟩⟩
  have bd : Bounded H I.card := fun A h => max A (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨I,(mem_filter.mp s).2,?_⟩
  let n := Fintype.card V
  change _ * (n:ℝ)^_ ≤ _
  have pl : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  by_cases pn : 0 < n
  case neg =>
    have pos : 0 < 1-1/(l:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : 0 < (l:ℝ))).mpr pl)
    rw [show n=0 by omega,Nat.cast_zero,zero_rpow pos.ne',mul_zero]
    exact Nat.cast_nonneg _
  obtain ⟨b,pb,nb,bn⟩ := root n l (by omega) pn
  obtain ⟨G,J,m,t⟩ := reduce (by omega : 3 ≤ l) hr rank avoid bd
  have z : (n:ℝ) ≤ C*b*I.card := by exact_mod_cast (est V G J b _ m t pb nb)
  rw [Real.rpow_sub (by positivity : 0 < (n:ℝ)),rpow_one]
  field_simp
  linarith only [z,mul_le_mul_of_nonneg_right bn (by positivity : 0 ≤ (C:ℝ)*I.card)]

theorem ramsey_of_indep (r l : ℕ) (hr : 3 ≤ r) (hl : 4 ≤ l)
    (ind : ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      Rank H r → ¬HasLoose H l → ∃ I, Indept H I ∧
        c*(Fintype.card V:ℝ)^((1:ℝ)-1/l) ≤ I.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((l:ℝ)/(l-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬HasLoose H l →
        ∃ S, S.card = t ∧ Indept H S := by
  obtain ⟨c,pc,proof⟩ := ind
  let d := (l:ℝ)/(l-1:ℝ)
  have pl : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  have p : 0 < (l:ℝ)-1 := by linarith
  have pd : 0 < d := by unfold d; positivity
  have pe : 0 < 1-1/(l:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : 0 < (l:ℝ))).mpr pl)
  have prod : d*(1-1/(l:ℝ)) = 1 := by unfold d;field_simp
  refine ⟨(1/c)^d+1,by positivity,?_⟩
  intro t ht
  have pt : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  let y := ((t:ℝ)/c)^d
  let n := ⌈y⌉₊
  have tn : (t:ℝ) ≤ c*(n:ℝ)^(1-1/(l:ℝ)) := by
    rw [← div_le_iff₀' pc]
    have b := rpow_le_rpow (by unfold y;positivity : 0 ≤ y) (Nat.le_ceil y) pe.le
    unfold y at b
    rwa [← rpow_mul (by positivity : 0 ≤ (t:ℝ)/c),prod,rpow_one] at b
  refine ⟨n,?_,?_⟩
  · have z : (n:ℝ) < y+1 := Nat.ceil_lt_add_one (by unfold y;positivity)
    change (n:ℝ) ≤ _ * (t:ℝ)^d
    rw [add_mul,one_mul,←mul_rpow (by positivity) (by positivity),one_div,inv_mul_eq_div]
    exact z.le.trans (add_le_add le_rfl (one_le_rpow pt pd.le))
  intro H rank fr
  obtain ⟨I,h,b⟩ := proof _ H (fun e he => by rw [rank e he];exact ⟨hr,le_rfl⟩) fr
  rw [Fintype.card_fin] at b
  obtain ⟨S,w,hS⟩ := exists_subset_card_eq (show t ≤ I.card by exact_mod_cast tn.trans b)
  exact ⟨S,hS,fun e he v => h e he (v.trans w)⟩
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {n m r l : ℕ} {S T U e : Finset V}

variable {g h b C t : ℕ}

/-- The two initial configurations in Sections 8 and 9. -/
def Base (J : Family V) (r l g : ℕ) (U : Finset V) :=
  if g = 0 then ∃ v, U = {v} else Roots J r l g U

/-- What is required of the extension argument. At the last even step
only the number of distinct available vertices matters. -/
structure Layers (H J : Family V) (r l b g C : ℕ) (S : Finset V) where
  start : Finset V → V
  ok : ∀ e ∈ H, start e ∈ e
  valid : ℕ → Finset V → Prop
  init : ∀ U, U ⊆ S → U.Nonempty → b^g ≤ U.card → Base J r l g U → valid 0 U
  block : ∀ h U, valid h U → ∃ W Z, W ⊆ U ∧ U.card ≤ C*W.card ∧ Blocked J W Z
  step : ∀ h U, valid h U → U.Nonempty → b^(g+2*h) ≤ U.card → g+2*h+2 ≤ l →
    ∀ M, M ⊆ S → U ⊆ M → CanPay H start b C M U ∨
      ∃ W, W ⊆ M ∧ 2*b^2*U.card ≤ W.card ∧ (g+2*h+3 ≤ l → valid (h+1) W)

def LayerMethod (r l C : ℕ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (H J : Family V)
    (b g : ℕ) (S : Finset V), Model H J r l → 0 < b → (g = 0 ∨ Range l g) →
    (g = 0 → Controlled J r l b S) → Nonempty (Layers H J r l b g C S)

lemma blocked_ind (mo : Model H J r l) {W Z : Finset V} (h : Blocked J W Z) : Indept H W := by
  intro e he sub
  have bad := h.2 _ (mo.sub he) (Disjoint.mono_left sub h.1)
  rw [inter_eq_left.mpr sub] at bad
  have := (mo.rank _ he).1
  omega

lemma eliminate (P : Layers H J r l b g C S)
    (mo : Model H J r l) (bd : Bounded H t)
    (pb : 0 < b) (pc : 0 < C) (pl : 4 ≤ l)
    (ng : g < l) (nb : Fintype.card V ≤ b^l) (small : C*b*t < Fintype.card V) :
    ∃ T, T ⊆ S ∧ S.card ≤ T.card + l*(4*C^2*b*t) ∧
      ∀ U, U ⊆ T → b^g ≤ U.card → ¬ Base J r l g U := by
  let A := fun h U => P.valid h U ∧ g+2*h < l ∧ b^(g+2*h) ≤ U.card
  have grow (h) (_ : h < l) (M : Finset V) (ms : M ⊆ S)
      (U : Finset V) (a : A h U) (u : U ⊆ M) :
      CanPay H P.start b C M U ∨ ∃ W, A (h+1) W ∧ W ⊆ M := by
    obtain ⟨v,lo,sz⟩ := a
    by_cases last : g+2*h+1 = l
    · obtain ⟨W,Z,_,ct,bl⟩ := P.block _ _ v
      have big : b^l ≤ C*b*t := by
        rw [←last,pow_succ,mul_right_comm C]
        exact Nat.mul_le_mul_right _ (sz.trans
          (ct.trans (Nat.mul_le_mul_left _ (bd W (blocked_ind mo bl)))))
      exact (small.not_ge (nb.trans big)).elim
    rcases P.step _ _ v (card_pos.mp ((pow_pos pb _).trans_le sz)) sz (by omega) _ ms u with
      cov|⟨W,sub,c,k⟩
    · exact .inl cov
    have times : 2*b^(g+2*(h+1)) ≤ W.card := by
      rw [show g+2*(h+1)=2+(g+2*h) by omega,pow_add,←mul_assoc]
      exact (Nat.mul_le_mul_left _ sz).trans c
    have low : g+2*h+3 ≤ l := by
      by_contra! z
      rw [show g+2*(h+1) = l by omega] at times
      have := card_le_univ W
      omega
    exact .inr ⟨W,⟨k low,by omega,by omega⟩,sub⟩
  obtain ⟨T,sub,ct,no⟩ := pack A bd P.ok pb pc grow (fun U a => by have := a.2.1;omega)
  refine ⟨T,sub,ct,?_⟩
  intro U u hu base
  have a := P.init U (u.trans sub) (card_pos.mp ((pow_pos pb _).trans_le hu)) hu base
  exact no U ⟨a,by simpa,by simpa⟩ u

lemma eliminate_all [Nonempty V] (steps : LayerMethod r l C)
    (mo : Model H J r l) (bd : Bounded H t) (pb : 0 < b) (pc : 0 < C)
    (pl : 4 ≤ l) (nb : Fintype.card V ≤ b^l) (small : C*b*t < Fintype.card V) :
    ∃ S, Fintype.card V ≤ S.card + l*(l*(4*C^2*b*t)) ∧ Quiet J r l b S := by
  let I := (range l).filter (Range l)
  have e (g) (hg : g ∈ I) : ∃ S : Finset V, Fintype.card V ≤ S.card + l*(4*C^2*b*t) ∧
      ∀ U, U ⊆ S → Roots J r l g U → U.card < b^g := by
    have m := (mem_filter.mp hg).2
    obtain ⟨P⟩ := steps V H J b g univ mo pb (.inr m) (by have := m.1;omega)
    obtain ⟨T,_,sz,no⟩ := eliminate P mo bd pb pc pl m.2.1 nb small
    rw [card_univ] at sz
    refine ⟨T,sz,fun U sub a => lt_of_not_ge (fun h => no U sub h ?_)⟩
    simpa [Base,show g ≠ 0 by have := m.1;omega] using a
  choose! R props using e
  let B := I.biUnion fun g => univ \ R g
  have sz : B.card ≤ l*(l*(4*C^2*b*t)) := by
    apply (total I (fun g => univ \ R g) (n:=l*(4*C^2*b*t)) ?_).trans
    · exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)
    intro g h
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := (props _ h).1
    omega
  refine ⟨univ \ B,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ];omega
  intro g hg U sub h
  have hi : g ∈ I := mem_filter.mpr ⟨mem_range.mpr hg.2.1,hg⟩
  refine (props g hi).2 U ?_ h
  intro x hx
  by_contra out
  exact (mem_sdiff.mp (sub hx)).2 (mem_biUnion.mpr ⟨g,hi,mem_sdiff.mpr ⟨mem_univ _,out⟩⟩)
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {n m r l : ℕ} {S T U e : Finset V}

/-- Combining the reverse and forward packing arguments. The sole
combinatorial input here is the construction of the layers. -/
theorem layer_estimate (r l C : ℕ) (hl : 4 ≤ l) (pc : 0 < C)
    (steps : LayerMethod r l C) :
    Estimate r l (C+4*(l+l*l)*(4*C^2)) := by
  intro V _ _ G J b t mo bd pb nb
  rw [add_mul,add_mul]
  by_cases easy : Fintype.card V ≤ C*b*t
  · exact easy.trans (Nat.le_add_right _ _)
  have small := lt_of_not_ge easy
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,cS,q⟩ := eliminate_all steps mo bd pb pc hl nb small
  obtain ⟨T,_,cT,w⟩ := opposite hl pb nb mo.size mo.avoid q
  obtain ⟨P⟩ := steps V G J b 0 T mo pb (.inl rfl) (fun _ => w)
  obtain ⟨U,_,sz,no⟩ := eliminate P mo bd pb pc hl (by omega) nb small
  have z : U = ∅ := eq_empty_of_forall_notMem fun v hv =>
    no {v} (singleton_subset_iff.mpr hv) (by simp) (by simp [Base])
  rw [z,card_empty] at sz
  rw [show 4*(l+l*l)*(4*C^2)*b*t = 4*(l*(4*C^2*b*t)+l*(l*(4*C^2*b*t))) by ring]
  omega

end LooseRamsey.Cyc
