module

public import LooseRamsey.Local
public import LooseRamsey.Structure

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Selection of an independent set by the potential method
-/

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

/-- A live constraint is indexed by the union of its support and its label. -/
structure Legal (H : Family V) (r : ℕ) (A I : Finset V) (C : Family V) : Prop where
  dis : Disjoint A I
  live : ∀ e ∈ C, e ⊆ A ∪ I
  low : ∀ e ∈ C, 2 ≤ (e ∩ A).card
  kind : ∀ e ∈ C, e ∈ H ∨ (e.card = 2 ∧ Expand H r e)
  cover : ∀ e ∈ H, e ⊆ A ∪ I → ∃ f ∈ C, f ⊆ e

def wt (w : V → ℝ) (A e : Finset V) := ∏ v ∈ e ∩ A, w v
def val (b L l : ℝ) (A I : Finset V) (C : Family V) (w : V → ℝ) :=
  2*(I.card:ℝ) + ∑ x ∈ A, entropy b L (w x) - l * ∑ e ∈ C, wt w A e

def adj (A : Finset V) (C : Family V) (x : V) :=
  univ.filter (fun y => x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y})

lemma adjSpec {x y : V} : y ∈ adj A C x ↔ x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y} := by
  simp [adj]

lemma adjMem {x y : V} (h : y ∈ adj A C x) : x ∈ A ∧ y ∈ A := by
  obtain ⟨_,e,_,he⟩ := adjSpec.mp h
  exact ⟨(mem_inter.mp (show x ∈ e ∩ A by rw [he]; simp)).2,
    (mem_inter.mp (show y ∈ e ∩ A by rw [he]; simp)).2⟩

lemma Legal.ind (h : Legal H r A I C) : Indept H I := by
  intro e he sub
  obtain ⟨f,hf,sf⟩ := h.cover e he (sub.trans subset_union_right)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.low _ hf))
  exact disjoint_left.mp h.dis (mem_inter.mp hx).2 (sub (sf (mem_inter.mp hx).1))

def keep (C : Family V) (D : Finset V) := C.filter (fun e => Disjoint e D)

lemma sameSup {e D : Finset V} (d : Disjoint e D) : e ∩ (A \ D) = e ∩ A := by
  ext x
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp d h.1⟩⟩

lemma Legal.drop (h : Legal H r A I C) (D : Finset V) :
    Legal H r (A \ D) (I \ D) (keep C D) := by
  refine ⟨h.dis.mono sdiff_subset sdiff_subset,?_,?_,?_,?_⟩
  · intro e he x hx
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    have hn := disjoint_left.mp hd hx
    have := h.live _ hc hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [sameSup hd]
    exact h.low e hc
  · exact fun e he => h.kind _ (mem_filter.mp he).1
  · intro e he s
    obtain ⟨f,hf,sf⟩ := h.cover e he (s.trans (union_subset_union sdiff_subset sdiff_subset))
    refine ⟨f,mem_filter.mpr ⟨hf,disjoint_left.mpr ?_⟩,sf⟩
    intro x hx
    have := s (sf hx)
    simp only [mem_union,mem_sdiff] at this
    tauto

lemma Legal.discard (h : Legal H r A I C) {D : Finset V} (hd : D ⊆ A) :
    Legal H r (A \ D) I (keep C D) := by
  have g := h.drop D
  rwa [sdiff_eq_self_of_disjoint (h.dis.symm.mono_right hd)] at g

lemma Legal.remove (h : Legal H r A I C) {s : V} (hs : s ∈ I) :
    Legal H r A (I.erase s) (keep C {s}) := by
  have g := h.drop {s}
  rwa [sdiff_eq_self_of_disjoint (h.dis.mono_right (singleton_subset_iff.mpr hs)),sdiff_singleton_eq_erase] at g

lemma Legal.select (h : Legal H r A I C) {x : V} (hx : x ∈ A) :
    Legal H r ((A \ adj A C x).erase x) (insert x I) (keep C (adj A C x)) := by
  have n : x ∉ adj A C x := fun h => (adjSpec.mp h).1 rfl
  have g := h.discard (D := adj A C x) (fun _ hy => (adjMem hy).2)
  have eq : (A \ adj A C x).erase x ∪ insert x I = (A \ adj A C x) ∪ I := by
    ext y
    by_cases hxy : y = x
    · subst y; simp [hx,n]
    · simp [hxy]
  refine ⟨?_,fun e he => eq.symm ▸ g.live _ he,?_,g.kind,fun e he hsub => g.cover e he (eq ▸ hsub)⟩
  · exact disjoint_left.mpr (fun y hy hi => (mem_insert.mp hi).elim (mem_erase.mp hy).1
      (disjoint_left.mp g.dis (mem_erase.mp hy).2))
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [inter_erase, sameSup hd]
    by_cases xx : x ∈ e ∩ A
    · by_contra! hh
      have hh2 : ((e ∩ A).erase x).card = 1 := by
        have := h.low e hc
        rw [card_erase_of_mem xx] at hh ⊢
        omega
      obtain ⟨y,hy⟩ := card_eq_one.mp hh2
      have yy : y ∈ (e ∩ A).erase x := by rw [hy]; simp
      have hey : y ∈ e := (mem_inter.mp (mem_erase.mp yy).2).1
      apply disjoint_left.mp hd hey
      exact adjSpec.mpr ⟨(mem_erase.mp yy).1.symm,e,hc,by rw [← hy,insert_erase xx]⟩
    · rw [erase_eq_of_notMem xx]; exact h.low _ hc
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

def witness (A I : Finset V) (C : Family V) (P : Finset V) : Finset V :=
  if h : ∃ e ∈ C, e ∩ A = P then h.choose ∩ I else ∅

def cfg (A I : Finset V) (C : Family V) (w : V → ℝ) : Config V V (↥C) where
  U e := e.val ∩ A
  T e := e.val ∩ I
  A := adj A C
  W x y := witness A I C {x,y}
  w := w

def splitX (H : Family V) (r : ℕ) (A I U T : Finset V) :=
  U ⊆ A ∧ T ⊆ I ∧ Expand H r (U ∪ T)

lemma cutInter {a b c d : Finset V} (di : Disjoint A I)
    (ha : a ⊆ A) (hb : b ⊆ I) (hc : c ⊆ A) (hd : d ⊆ I) :
    (a ∪ b) ∩ (c ∪ d) = (a ∩ c) ∪ (b ∩ d) := by
  ext x
  have h : x ∈ a → x ∉ d := fun hx => disjoint_left.mp (di.mono ha hd) hx
  have j : x ∈ c → x ∉ b := fun hx => disjoint_left.mp (di.mono hc hb) hx
  simp only [mem_inter,mem_union]
  tauto

lemma cutCard {a b c d : Finset V} (di : Disjoint A I)
    (ha : a ⊆ A) (hb : b ⊆ I) (hc : c ⊆ A) (hd : d ⊆ I) :
    ((a ∪ b) ∩ (c ∪ d)).card = (a ∩ c).card + (b ∩ d).card := by
  rw [cutInter di ha hb hc hd, card_union_of_disjoint
    (di.mono (inter_subset_left.trans ha) (inter_subset_left.trans hb))]

lemma Legal.geo (h : Legal H r A I C) (sp : Sparse H r K) :
    (cfg A I C w).Geometry r (splitX H r A I) := by
  have ex (e : ↥C) : Expand H r e.val :=
    (h.kind _ e.property).elim exEdge (fun hh => hh.2)
  constructor
  · intro x y
    change y ∈ adj A C x ↔ x ∈ adj A C y
    rw [adjSpec,adjSpec,pair_comm x y,ne_comm]
  · exact fun x hx => (adjSpec.mp hx).1 rfl
  · intro x y _
    change witness A I C {x,y} = witness A I C {y,x}
    rw [pair_comm]
  · intro x y hy
    have t := (adjSpec.mp hy).2
    exact ⟨⟨t.choose,t.choose_spec.1⟩,t.choose_spec.2,by simp [cfg,witness,t]⟩
  · exact fun e => (card_le_card inter_subset_left).trans (exSize sp.rank (ex e))
  · exact fun e => h.low e.val e.property
  · exact fun e => (card_le_card inter_subset_left).trans (exSize sp.rank (ex e))
  · intro e
    refine ⟨inter_subset_right,inter_subset_right,?_⟩
    change Expand H r ((e.val ∩ A) ∪ (e.val ∩ I))
    rw [← inter_union_distrib_left,inter_eq_left.mpr (h.live _ e.property)]
    exact ex e
  · rintro a b c d f g ⟨ha,hb,x⟩ ⟨hc,hd,y⟩ ⟨hf,hg,z⟩ u v j e i
    apply exFree sp.rank sp.free x y z
    refine ⟨(cutCard h.dis ha hb hc hd).trans u,(cutCard h.dis ha hb hf hg).trans v,
      (cutCard h.dis hc hd hf hg).trans j,?_⟩
    rw [cutInter h.dis ha hb hc hd,cutInter h.dis (inter_subset_left.trans ha)
      (inter_subset_left.trans hb) hf hg,e,i,union_empty]

lemma Legal.many (h : Legal H r A I C) (sp : Sparse H r K) (P : Finset V)
    (hp : P.card = 2) (D : Finset (↥C)) (big : K < D.card)
    (sub : ∀ e ∈ D, P ⊆ e.val) : Expand H r P := by
  by_contra hn
  have inc : D.card ≤ (through H P).card := by
    apply card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
    intro e he
    have fs := sub e he
    refine mem_filter.mpr ⟨?_,fs⟩
    rcases h.kind _ e.property with a|⟨u,v⟩
    · exact a
    · have eq := eq_of_subset_of_card_le fs (u.trans hp.symm).le
      exact (hn (eq.symm ▸ v)).elim
  exact (not_lt.mpr (inc.trans (sp.code P hp hn))) big

lemma Legal.cross (h : Legal H r A I C) (sp : Sparse H r K)
    (s x : V) (hi : (K:ℝ) < ((cfg A I C w).inc s x).card) :
    splitX H r A I {x} {s} := by
  let D := (cfg A I C w).inc s x
  have k : K < D.card := Nat.cast_lt.mp hi
  have spec (e : ↥C) (he : e ∈ D) : x ∈ e.val ∩ A ∧ s ∈ e.val ∩ I :=
    ⟨(mem_filter.mp he).2,(mem_filter.mp (mem_filter.mp he).1).2⟩
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) k)
  have a := (mem_inter.mp (spec e he).1).2
  have i := (mem_inter.mp (spec e he).2).2
  have ne : x ≠ s := fun eq => disjoint_left.mp h.dis a (eq.symm ▸ i)
  refine ⟨singleton_subset_iff.mpr a,singleton_subset_iff.mpr i,?_⟩
  rw [singleton_union]
  apply h.many sp _ (card_pair ne) D k
  intro f hf
  exact insert_subset_iff.mpr ⟨(mem_inter.mp (spec f hf).1).1,
    singleton_subset_iff.mpr (mem_inter.mp (spec f hf).2).1⟩
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

def replaceP (C : Family V) (P : Finset V) := insert P (C.filter (fun e => ¬ P ⊆ e))

lemma Legal.replace (h : Legal H r A I C) {P : Finset V} (ha : P ⊆ A)
    (hp : P.card = 2) (he : Expand H r P) : Legal H r A I (replaceP C P) := by
  refine ⟨h.dis,?_,?_,?_,?_⟩
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact ha.trans subset_union_left
    · exact h.live e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · rw [inter_eq_left.mpr ha,hp]
    · exact h.low e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact .inr ⟨hp,he⟩
    · exact h.kind e (mem_filter.mp hh).1
  · intro e hm sub
    obtain ⟨f,hf,s⟩ := h.cover e hm sub
    by_cases g : P ⊆ f
    · exact ⟨P,mem_insert_self _ _,g.trans s⟩
    · exact ⟨f,mem_insert_of_mem (mem_filter.mpr ⟨hf,g⟩),s⟩

lemma Legal.cap (h : Legal H r A I C) (sp : Sparse H r K)
    (hw : ∀ x, 0 < w x) (hc : ∀ x, w x ≤ 1) (hl : 0 ≤ l)
    (opt : ∀ B, Legal H r A I B → val b L l A I C w ≤ val b L l A I B w → C.card ≤ B.card)
    (x y : V) (hne : x ≠ y) : (cfg A I C w).D x y ≤ K := by
  let c := cfg A I C w
  let P : Finset V := {x,y}
  have hp : P.card = 2 := card_pair hne
  have sub (e : ↥C) (he : e ∈ c.P x y) : P ⊆ e.val ∩ A := by
    obtain ⟨_,_,xx,yy⟩ := mem_filter.mp he
    exact insert_subset_iff.mpr ⟨xx,singleton_subset_iff.mpr yy⟩
  by_contra! hh
  have big : K < (c.P x y).card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    refine lt_of_lt_of_le hh ?_
    unfold Config.D
    apply le_trans (sum_le_card_nsmul _ _ 1 ?_)
    · rw [nsmul_eq_mul,mul_one]
    · intro e _
      generalize ((cfg A I C w).U e \ {x, y}) = S
      change (∏ v ∈ S, w v) ≤ 1
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha]
        exact (mul_le_of_le_one_right (hw a).le ih).trans (hc a)
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  have pa := (sub e he).trans inter_subset_right
  have exp := h.many sp P hp _ big (fun e he => (sub e he).trans inter_subset_left)
  have D : c.P x y = univ.filter (fun e : ↥C => P ⊆ e.val) := by
    ext e
    simp only [Config.P,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ht => (sub e (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans inter_subset_left
    · intro hf
      have st : P ⊆ e.val ∩ A := subset_inter hf pa
      exact ⟨hne,st (by simp [P]),st (by simp [P])⟩
  have lift (f : Finset V → ℝ) :
      (∑ e ∈ c.P x y, f e.val) = ∑ e ∈ C with P ⊆ e, f e := by
    rw [D,sum_filter,sum_filter]
    exact sum_coe_sort C (fun e => if P ⊆ e then f e else 0)
  have eq : (∑ e ∈ C with P ⊆ e, wt w A e) = c.D x y * (w x*w y) := by
    rw [← lift,Config.D,sum_mul,← prod_pair hne]
    exact sum_congr rfl (fun e he => (prod_sdiff (f:=w) (sub e he)).symm)
  have lo : (1:ℝ) ≤ c.D x y := (show (1:ℝ) ≤ K by exact_mod_cast sp.k1).trans hh.le
  have wc : wt w A P ≤ ∑ e ∈ C with P ⊆ e, wt w A e := by
    rw [eq,wt,inter_eq_left.mpr pa,prod_pair hne]
    exact le_mul_of_one_le_left (mul_pos (hw x) (hw y)).le lo
  have np : P ∉ C.filter (fun e => ¬ P ⊆ e) := by simp
  have valinc : val b L l A I C w ≤ val b L l A I (replaceP C P) w := by
    unfold val replaceP
    rw [sum_insert np]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ hl
    exact (add_le_add_left wc _).trans_eq (sum_filter_add_sum_filter_not C (P ⊆ ·) (wt w A))
  have ar := opt _ (h.replace pa hp exp) valinc
  rw [replaceP,card_insert_of_notMem np] at ar
  have ca := lift (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj] at ca
  have := card_filter_add_card_filter_not (s:=C) (P ⊆ ·)
  have := sp.k1
  omega
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

def boost (D : Finset V) (m : ℝ) (w : V → ℝ) (x : V) := if x ∈ D then m*w x else w x
lemma boost_ge {D : Finset V} {m : ℝ} (hm : 1 ≤ m) (hw : ∀ v, 0 < w v) (x : V) :
    w x ≤ boost D m w x := by
  unfold boost
  split
  · exact le_mul_of_one_le_left (hw x).le hm
  · exact le_rfl

lemma weightBoost (D A e : Finset V) (m : ℝ) (w : V → ℝ) :
    wt (boost D m w) A e = m^(D ∩ (e ∩ A)).card * wt w A e := by
  unfold wt
  rw [inter_comm D,← prod_const,← prod_ite_mem _ D (fun _ => m),← prod_mul_distrib]
  exact prod_congr rfl (fun v _ => by by_cases h : v ∈ D <;> simp [boost,h])

def ent (b L : ℝ) (w : V → ℝ) (A : Finset V) := ∑ x ∈ A, entropy b L (w x)
lemma entBoost (b L : ℝ) {D : Finset V} (hd : D ⊆ A) (m : ℝ) (w : V → ℝ) :
    ent b L (boost D m w) A = ent b L w (A \ D) + ∑ x ∈ D, entropy b L (m*w x) := by
  unfold ent
  rw [← sum_sdiff hd (f:=fun x => entropy b L (boost D m w x))]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun x hx => by simp [boost,(mem_sdiff.mp hx).2]))
    (sum_congr rfl (fun x hx => by simp [boost,hx]))

lemma dropE (C : Family V) (A D : Finset V) (w : V → ℝ) :
    (∑ e ∈ keep C D, wt w (A \ D) e) =
    ∑ e ∈ C, if Disjoint e D then wt w A e else 0 := by
  unfold keep
  rw [← sum_filter]
  exact sum_congr rfl fun e he => by rw [wt,wt,sameSup (mem_filter.mp he).2]

lemma dropLe (C : Family V) (A D : Finset V) (hw : ∀ x, 0 < w x) :
    (∑ e ∈ keep C D, wt w (A \ D) e) ≤ ∑ e ∈ C, wt w A e := by
  rw [dropE]
  apply sum_le_sum
  intro e _
  split
  · exact le_rfl
  · exact prod_nonneg (fun x _ => (hw x).le)

lemma interzero {D e : Finset V} (hd : D ⊆ A) :
    (D ∩ (e ∩ A)).card = 0 ↔ Disjoint e D := by
  rw [show D ∩ (e ∩ A) = e ∩ D by rw [inter_comm e,← inter_assoc,inter_eq_left.mpr hd,inter_comm],
    card_eq_zero,disjoint_iff_inter_eq_empty]

def Short (H : Family V) (r : ℕ) (p b L l : ℝ) (A I : Finset V) (C : Family V) (w : V → ℝ) :=
  ∀ (A' I' : Finset V) (C' : Family V) (w' : V → ℝ), Legal H r A' I' C' →
    (∀ x, p ≤ w' x) → 2*A'.card+I'.card < 2*A.card+I.card →
    val b L l A' I' C' w' ≤ val b L l A I C w

lemma Short.below (opt : Short H r p b L l A I C w) (h : Legal H r A I C)
    (hw : ∀ x, p ≤ w x) (hp : 0 < p) (hb : 0 < b) (hL : 0 < L) (hl : 0 ≤ l) :
    ∀ x ∈ A, w x ≤ b := by
  intro x hx
  by_contra! hn
  have trim := opt _ _ _ w (h.discard (singleton_subset_iff.mpr hx)) hw (by
    rw [sdiff_singleton_eq_erase]
    have := card_erase_lt_of_mem hx
    omega)
  have he : entropy b L (w x) < 0 := by
    have := hp.trans_le (hw x)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg this
      (Real.log_neg (by positivity) ((div_lt_one this).mpr hn))) hL
  have en := mul_le_mul_of_nonneg_left (dropLe C A {x} (fun v => hp.trans_le (hw v))) hl
  have t := sum_sdiff (singleton_subset_iff.mpr hx) (f:=fun x => entropy b L (w x))
  rw [sum_singleton] at t
  unfold val at trim
  linarith only [trim,t,en,he]
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

lemma aliveLevel {s x : V} {i : ℕ} (hx : x ∈ Z (cfg A I C w).d η s i) :
    x ∈ A ∧ s ∈ I := by
  by_contra hn
  have he : (cfg A I C w).inc s x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    exact hn ⟨(mem_inter.mp (mem_filter.mp h).2).2,
      (mem_inter.mp (mem_filter.mp (mem_filter.mp h).1).2).2⟩
  have hi := (mem_filter.mp hx).2
  simp [Config.d, he] at hi

lemma wdEnergy {D : Finset V} (hd : D ⊆ A) {s : V} (hs : s ∈ I) (m : ℝ)
    (C : Family V) (w : V → ℝ) :
    let c := cfg A I C w
    (∑ e, (c.u e - newEnergy m (c.u e) (D ∩ c.U e).card (e ∈ c.tags s))) =
      (∑ e ∈ C, wt w A e) -
      ((1-m⁻¹)*(∑ e ∈ keep C D, wt w (A \ D) e) +
        m⁻¹ * ∑ e ∈ keep C {s}, wt (boost D m w) A e) := by
  intro c
  rw [dropE,keep,sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_coe_sort C]
  apply sum_congr rfl
  intro e _
  have tag : e ∈ c.tags s ↔ s ∈ e.val := by simp [c,cfg,Config.tags,hs]
  have kk : (D ∩ c.U e).card = 0 ↔ Disjoint e.val D := interzero hd
  have en : c.u e = wt w A e.val := rfl
  rw [newEnergy,if_congr kk rfl rfl,if_congr tag rfl rfl,weightBoost,en]
  by_cases g : s ∈ e.val <;> simp [g,disjoint_singleton_right,c,cfg]

lemma Short.wd (opt : Short H r p b L l A I C w) (h : Legal H r A I C)
    (hw : ∀ x, p ≤ w x) (hp : 0 < p) (η : ℝ) (s : V) (hs : s ∈ I) (i : ℕ) :
    (cfg A I C w).withdraw b η L l s i ≤ 0 := by
  let c := cfg A I C w
  let D := Z c.d η s i
  let m := (2:ℝ)^(i+1)
  have one : 1 ≤ m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hm : 0 < m := zero_lt_one.trans_le one
  have ha : D ⊆ A := fun _ hv => (aliveLevel hv).1
  have k : val b L l (A \ D) I (keep C D) w ≤ val b L l A I C w := by
    by_cases d : D = ∅
    · simp [d,keep]
    apply opt _ _ _ _ (h.discard ha) hw
    have q := card_sdiff_add_card_inter A D
    rw [inter_eq_right.mpr ha] at q
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr d)
    omega
  have u := opt _ _ _ (boost D m w) (h.remove hs)
    (fun x => (hw x).trans (boost_ge one (fun y => hp.trans_le (hw y)) x))
    (by have := card_erase_lt_of_mem hs; omega)
  have t : ((I.erase s).card : ℝ) + 1 = I.card := by exact_mod_cast card_erase_add_one hs
  have ee := wdEnergy ha hs m C w
  have add : ent b L w (A \ D) + ent b L w D = ent b L w A := sum_sdiff ha
  have raw : c.withdraw b η L l s i = -2*m⁻¹ -
      (ent b L w D - m⁻¹ * ∑ v ∈ D, entropy b L (m*w v)) +
      l * ((∑ e ∈ C, wt w A e) -
      ((1-m⁻¹)*(∑ e ∈ keep C D, wt w (A \ D) e) +
        m⁻¹ * ∑ e ∈ keep C {s}, wt (boost D m w) A e)) := by
    unfold Config.withdraw
    dsimp only
    rw [sum_sub_distrib,← mul_sum,← ee]
    rfl
  rw [raw]
  unfold val at k u
  have bump := entBoost b L ha m w
  unfold ent at add bump ⊢
  rw [bump] at u
  have nn : 0 ≤ 1-m⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ one)
  linarith only [mul_le_mul_of_nonneg_left k nn,mul_le_mul_of_nonneg_left u (inv_pos.mpr hm).le,
    congrArg (fun z : ℝ => m⁻¹ * z) t,add]
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

lemma pairHits {x : V} {e : Finset V} (hc : e ∈ C) (hx : x ∈ e ∩ A)
    (h : (e ∩ A).card = 2) : ¬ Disjoint e (adj A C x) := by
  obtain ⟨a,d,ne,eq⟩ := card_eq_two.mp h
  have hd : d ∈ e := (mem_inter.mp (show d ∈ e ∩ A by rw [eq]; simp)).1
  have ha : a ∈ e := (mem_inter.mp (show a ∈ e ∩ A by rw [eq]; simp)).1
  rw [eq] at hx
  rcases mem_insert.mp hx with rfl|hs
  · exact fun dis => disjoint_left.mp dis hd (adjSpec.mpr ⟨ne,e,hc,eq⟩)
  · obtain rfl := mem_singleton.mp hs
    exact fun dis => disjoint_left.mp dis ha (adjSpec.mpr ⟨ne.symm,e,hc,eq.trans (pair_comm _ _)⟩)

lemma rowTrial {x : V} (hx : x ∈ A) (hq : 0 < 1-w x) (e : ↥C) :
    let c := cfg A I C w
    let D := adj A C x
    c.trialEnergy x e =
      w x * (if Disjoint e.val D then wt w ((A \ D).erase x) e.val else 0) +
      (1-w x) * (if Disjoint e.val {x} then wt (boost D (1-w x)⁻¹ w) A e.val else 0) := by
  intro c D
  have hd : D ⊆ A := fun _ hy => (adjMem hy).2
  have mem : x ∈ c.U e ↔ x ∈ e.val := by simp [c,cfg,hx]
  have no : (c.U e ∩ c.A x).Nonempty ↔ ¬ Disjoint e.val D := by
    rw [← interzero hd,inter_comm D,card_eq_zero]
    exact nonempty_iff_ne_empty
  by_cases xx : x ∈ e.val
  · rw [Config.trialEnergy,ite_eq_left (mem.mpr xx),ite_eq_right (by simpa using xx : ¬Disjoint e.val {x}),
      mul_zero,add_zero]
    by_cases de : Disjoint e.val D
    · have g : ¬((c.U e).card = 2 ∨ (c.U e ∩ c.A x).Nonempty) :=
        fun h => h.elim (fun t => pairHits e.property (mem.mpr xx) t de) (fun t => no.mp t de)
      rw [ite_eq_right g,ite_eq_left de,wt,inter_erase,sameSup de]; rfl
    · rw [ite_eq_left (Or.inr (no.mpr de)),ite_eq_right de,mul_zero]
  · rw [Config.trialEnergy,ite_eq_right (mt mem.mp xx),ite_eq_left (by simpa using xx : Disjoint e.val {x}),weightBoost]
    change ((1-w x)⁻¹)^((e.val ∩ A ∩ D).card-1) * wt w A e.val = _
    rw [inter_comm D]
    by_cases de : Disjoint e.val D
    · have z := (interzero hd).mpr de
      rw [inter_comm] at z
      unfold wt
      rw [ite_eq_left de,inter_erase,sameSup de,
        erase_eq_of_notMem (show x ∉ e.val ∩ A by simp [xx]),z]
      simp only [Nat.zero_sub,pow_zero]
      ring
    · have h : 0 < (e.val ∩ A ∩ D).card := card_pos.mpr (no.mpr de)
      rw [ite_eq_right de,mul_zero,zero_add,← mul_assoc]
      generalize (e.val ∩ A ∩ D).card = k at h ⊢
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.succ_sub_one,pow_succ',← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]

lemma trEnergy {x : V} (hx : x ∈ A) (hq : 0 < 1-w x) (C : Family V) (I : Finset V) :
    let c := cfg A I C w
    let D := adj A C x
    (∑ e, (c.u e - c.trialEnergy x e)) =
      (∑ e ∈ C, wt w A e) -
      (w x*(∑ e ∈ keep C D, wt w ((A \ D).erase x) e) +
      (1-w x) * ∑ e ∈ keep C {x}, wt (boost D (1-w x)⁻¹ w) (A.erase x) e) := by
  intro c D
  rw [← sdiff_singleton_eq_erase (s:=A) (a:=x),dropE C A {x},keep,sum_filter,
      mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_coe_sort C]
  exact sum_congr rfl (fun e _ => congrArg (c.u e - ·) (rowTrial (I:=I) hx hq e))
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

lemma Short.tr (opt : Short H r p b L l A I C w) (h : Legal H r A I C)
    (hw : ∀ x, p ≤ w x) (hp : 0 < p) (x : V) (hx : x ∈ A) (hq : w x ≤ 1/2) :
    (cfg A I C w).trial b L l x ≤ 0 := by
  let c := cfg A I C w
  let D := adj A C x
  let m := (1-w x)⁻¹
  have wp := hp.trans_le (hw x)
  have h1 : 0 < 1-w x := by linarith
  have one : 1 ≤ m := (one_le_inv₀ h1).mpr (by linarith)
  have n : x ∉ D := fun h => (adjSpec.mp h).1 rfl
  have ha : D ⊆ A := fun _ hv => (adjMem hv).2
  have xh : x ∈ A \ D := mem_sdiff.mpr ⟨hx,n⟩
  have xi : x ∉ I := disjoint_left.mp h.dis hx
  have a := opt _ _ _ w (h.select hx) hw (by
    have t := card_erase_lt_of_mem xh
    have u := card_le_card (show A \ D ⊆ A from sdiff_subset)
    rw [card_insert_of_notMem xi]
    change 2*((A \ D).erase x).card + _ < _
    omega)
  have g := h.discard (singleton_subset_iff.mpr hx)
  rw [sdiff_singleton_eq_erase] at g
  have d := opt _ _ _ (boost D m w) g
    (fun x => (hw x).trans (boost_ge one (fun y => hp.trans_le (hw y)) x))
    (by have := card_erase_lt_of_mem hx; omega)
  have aa : ((insert x I).card:ℝ) = (I.card:ℝ) + 1 := by rw [card_insert_of_notMem xi]; push_cast; rfl
  have en := trEnergy hx h1 C I
  have sum1 : ent b L w ((A \ D).erase x) + entropy b L (w x) = ent b L w (A \ D) :=
    sum_erase_add _ _ xh
  have sum2 : ent b L (boost D m w) (A.erase x) + entropy b L (w x) =
      ent b L (boost D m w) A := by
    have k := sum_erase_add A (fun v => entropy b L (boost D m w v)) hx
    rwa [show boost D m w x = w x by simp [boost,n]] at k
  have add : ent b L w (A \ D) + ent b L w D = ent b L w A := sum_sdiff ha
  rw [entBoost b L ha] at sum2
  have raw : c.trial b L l x = 2*w x - entropy b L (w x) -
      (ent b L w D - (1-w x) * ∑ v ∈ D, entropy b L (m*w v)) +
      l * ((∑ e ∈ C, wt w A e) -
      (w x*(∑ e ∈ keep C D, wt w ((A \ D).erase x) e) +
      (1-w x) * ∑ e ∈ keep C {x}, wt (boost D m w) (A.erase x) e)) := by
    unfold Config.trial
    rw [sum_sub_distrib,← mul_sum,← en]
    simp only [c,cfg,D,m,ent,div_eq_inv_mul]
  rw [raw]
  change val b L l ((A \ D).erase x) _ (keep C D) _ ≤ _ at a
  unfold val at a d
  rw [aa] at a
  unfold ent at sum1 sum2 add ⊢
  linarith only [mul_le_mul_of_nonneg_left a wp.le,mul_le_mul_of_nonneg_left d h1.le,
    congrArg (fun z : ℝ => w x * z) sum1,congrArg (fun z : ℝ => (1-w x) * z) sum2,add]
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

structure Rates (r K : ℕ) (p b L l η : ℝ) : Prop where
  pp : 0 < p
  pb : p ≤ b
  cap : b ≤ 1/2
  he : 0 < η
  small : K*b < η
  log : L = Real.log (b/p)
  hL : 0 < L
  hl : l = 2*r/(η*L)
  four : 4/L ≤ l
  heq : Config.a r*(K+1)*η = 1/(2*r)

lemma Short.stopped (opt : Short H r p b L l A I C w) (h : Legal H r A I C)
    (hw : ∀ x, p ≤ w x) (hc : ∀ x, w x ≤ b) (sp : Sparse H r K)
    (rates : Rates r K p b L l η)
    (small : ∀ B, Legal H r A I B → val b L l A I C w ≤ val b L l A I B w → C.card ≤ B.card) :
    ∑ x ∈ A, w x ≤ 2*(I.card:ℝ) := by
  let c := cfg A I C w
  have pos := fun x => rates.pp.trans_le (hw x)
  have bp := rates.pp.trans_le rates.pb
  have half := fun x => (hc x).trans rates.cap
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) sp.r3)
  have hp := rates.hL
  have hl : 0 < l := lt_of_lt_of_le (by positivity : (0:ℝ) < 4/L) rates.four
  have g := h.geo (w:=w) sp
  have hh (x : V) : Real.log (b/w x) ≤ L := by
    rw [rates.log]
    exact Real.log_le_log (div_pos bp (pos x)) (div_le_div_of_nonneg_left bp.le rates.pp (hw x))
  let a := Config.a r
  let J := fun s : V => univ.sup (fun x => ⌊c.d s x/η⌋₊)
  have hJ (s x : V) : ⌊c.d s x/η⌋₊ ≤ J s := le_sup (f:=fun x => ⌊c.d s x/η⌋₊) (mem_univ x)
  have ca := h.cap sp pos (fun x => (half x).trans (by norm_num)) hl.le small
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have bd := c.count g pos η K rates.he K0 ca J hJ
  have wsum : l/(2*r)*c.R η J - 2*I.card ≤ 0 := by
    have aux (s : V) : l/(2*r)*(∑ i ∈ range (J s), c.Rs η s i) ≤ if s ∈ I then 2 else 0 := by
      by_cases si : s ∈ I
      · rw [ite_eq_left si,mul_sum]
        apply le_trans _ (removal_cost (J s))
        apply sum_le_sum
        intro i _
        have t := c.withdraw_bound g pos b η K L l bp (rates.cap.trans (by norm_num)) rates.he
          rates.small hc (h.cross sp) hr hp rates.hl s i
        exact sub_nonpos.mp (t.trans (opt.wd h hw rates.pp η s si i))
      · have z (i : ℕ) : Z c.d η s i = ∅ :=
          eq_empty_of_forall_notMem fun _ hx => si (aliveLevel hx).2
        simp [Config.Rs,z,si]
    rw [sub_nonpos, Config.R, mul_sum]
    apply le_trans (sum_le_sum (s:=univ) (fun s _ => aux s))
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  have tr : (∑ x ∈ A, w x) + (l - 2/L)*c.M - l*a*(∑ x, c.w x*c.F x) ≤ 0 := by
    have aux (x : V) : (if x ∈ A then w x else 0) + (l-2/L)*(c.w x*c.m x) -
        l*a*(c.w x*c.F x) ≤ 0 := by
      by_cases hx : x ∈ A
      · rw [ite_eq_left hx,← mul_assoc,← mul_assoc]
        exact (c.trial_bound g pos half b L l bp hp hl.le hh x).trans (opt.tr h hw rates.pp x hx (half x))
      · have empty : c.A x = ∅ :=
          eq_empty_of_forall_notMem (fun _ hy => hx (adjMem hy).1)
        have bn : c.bad x = ∅ := by simp [Config.bad,empty]
        simp [Config.m,Config.F,bn,empty,hx]
    have su := sum_nonpos (s:=univ) (fun x _ => aux x)
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_mem,univ_inter,← mul_sum,← mul_sum] at su
    exact su
  have hm : 0 ≤ c.M := sum_nonneg (fun x _ => mul_nonneg (pos x).le
    (sum_nonneg fun y _ => (pos y).le))
  by_contra! ha
  have t := drift r K a η l L c.M (c.R η J) (∑ x, c.w x*c.F x) _ _ 0 0 1 hr
    (by unfold a Config.a; positivity) hp rates.four hm (by norm_num) ha rates.heq bd wsum tr
  norm_num at t
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L l η : ℝ}

structure Node (V : Type) where
  A : Finset V
  I : Finset V
  C : Family V
  w : V → ℝ

lemma state_bound (sp : Sparse H r K) (rates : Rates r K p b L l η) (bd : Bounded H t)
    (h : Legal H r A I C) (hw : ∀ x, p ≤ w x) :
    val b L l A I C w ≤ 4*t := by
  have bp := rates.pp.trans_le rates.pb
  have lp : 0 ≤ l := (div_nonneg (by norm_num) rates.hL.le).trans rates.four
  by_contra! bad
  let B : Node V → Prop := fun s =>
    Legal H r s.A s.I s.C ∧ (∀ x, p ≤ s.w x) ∧ 4*(t:ℝ) < val b L l s.A s.I s.C s.w
  let f : Node V → ℕ := fun s => 2*s.A.card+s.I.card
  obtain ⟨y,hy,lo⟩ := minimal f B ⟨⟨A,I,C,w⟩,h,hw,bad⟩
  obtain ⟨s,⟨⟨g,wt0,gt⟩,sf⟩,lc⟩ := minimal (fun n : Node V => n.C.card)
    (fun n => B n ∧ f n = f y) ⟨y,hy,rfl⟩
  have opt : Short H r p b L l s.A s.I s.C s.w := by
    intro a i c v legal ge less
    by_contra! grow
    exact not_lt.mpr (sf.le.trans (lo ⟨a,i,c,v⟩ ⟨legal,ge,gt.trans grow⟩)) less
  have hw0 := opt.below g wt0 rates.pp bp rates.hL lp
  let u := fun x => min (s.w x) b
  have ue (x : V) (hx : x ∈ s.A) : u x = s.w x := min_eq_left (hw0 x hx)
  have eq : val b L l s.A s.I s.C u = val b L l s.A s.I s.C s.w := by
    unfold val
    rw [sum_congr (s₂:=s.A) rfl (g:=fun x => entropy b L (s.w x))
      (fun x hx => congrArg (entropy b L) (ue x hx))]
    have we (e : Finset V) : wt u s.A e = wt s.w s.A e :=
      prod_congr rfl fun x hx => ue x (mem_inter.mp hx).2
    simp_rw [we]
  have gw (x : V) : p ≤ u x := le_min (wt0 x) rates.pb
  have small : ∀ D, Legal H r s.A s.I D → val b L l s.A s.I s.C u ≤ val b L l s.A s.I D u →
      s.C.card ≤ D.card := by
    intro D hd t1
    rw [eq] at t1
    exact lc ⟨s.A,s.I,D,u⟩ ⟨⟨hd,gw,gt.trans_le t1⟩,sf⟩
  have opt' : Short H r p b L l s.A s.I s.C u := by
    intro aa ii cc ww hh ww' ll
    rw [eq]
    exact opt aa ii cc ww hh ww' ll
  have st := opt'.stopped g gw (fun x => min_le_right _ _) sp rates small
  have en : (∑ v ∈ s.A, entropy b L (u v)) ≤ ∑ v ∈ s.A, u v := by
    apply sum_le_sum
    intro v _
    have uv := rates.pp.trans_le (gw v)
    rw [entropy,div_le_iff₀ rates.hL]
    apply mul_le_mul_of_nonneg_left _ uv.le
    rw [rates.log]
    exact Real.log_le_log (div_pos bp uv) (div_le_div_of_nonneg_left bp.le rates.pp (gw v))
  have nn : 0 ≤ l * ∑ e ∈ s.C, wt u s.A e :=
    mul_nonneg lp (sum_nonneg fun e _ => prod_nonneg fun x _ => rates.pp.le.trans (gw x))
  have it : (s.I.card:ℝ) ≤ t := Nat.cast_le.mpr (bd _ g.ind)
  rw [← eq] at gt
  unfold val at gt
  linarith only [en,nn,st,it,gt]

theorem sampling (sp : Sparse H r K) (rates : Rates r K p b L l η) (bd : Bounded H t) :
    (Fintype.card V:ℝ)*p - l*(∑ e ∈ H, p^e.card) ≤ 4*t := by
  have g : Legal H r univ ∅ H := by
    refine ⟨by simp,by simp,?_,fun _ he => .inl he,fun e he _ => ⟨e,he,Subset.rfl⟩⟩
    intro e he
    rw [inter_univ]
    exact le_trans (by decide : 2 ≤ 3) (sp.rank e he).1
  have k := state_bound sp rates bd g (w:=fun _ => p) (fun _ => le_rfl)
  have id : entropy b L p = p := by
    rw [entropy,← rates.log,mul_div_cancel_right₀ _ rates.hL.ne']
  simpa [val,wt,id] using k
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
/-- Constants depend only on the rank and the nonexpandable pair bound. -/
structure Cost (r K : ℕ) (b M : ℝ) : Prop where
  bp : 0 < b
  cap : b ≤ 1/2
  mp : 0 < M
  make : ∀ p : ℝ, 0 < p → p ≤ b → 0 < log (b/p) →
    ∃ η, Rates r K p b (log (b/p)) (M / log (b/p)) η

lemma costs (r3 : 3 ≤ r) (k1 : 1 ≤ K) : ∃ b M, Cost r K b M := by
  have hr : (3:ℝ) ≤ r := by exact_mod_cast r3
  have hk : (1:ℝ) ≤ K := by exact_mod_cast k1
  have ar : (1:ℝ) ≤ Config.a r :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  let η := 1/(2*(r:ℝ))/(Config.a r*(K+1))
  have he : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 := by
    unfold η
    exact div_le_one_of_le₀ ((div_le_one_of_le₀ (by linarith) (by positivity) :
      (1:ℝ)/(2*r) ≤ 1).trans (one_le_mul_of_one_le_of_one_le ar (by linarith))) (by positivity)
  let b := η/(2*K)
  have bp : 0 < b := by unfold b; positivity
  have cap : b ≤ 1/2 := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    linarith
  have small : K*b < η := by
    unfold b
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<2*K)]
    nlinarith
  have M4 : (4:ℝ) ≤ 2*r/η := (le_div_iff₀ he).mpr (by linarith)
  refine ⟨b,2*r/η,bp,cap,by linarith,?_⟩
  intro p pp pb pl
  refine ⟨η,pp,pb,cap,he,small,rfl,pl,by ring,
    div_le_div_of_nonneg_right M4 pl.le,?_⟩
  exact mul_div_cancel₀ _ (by positivity : Config.a r*(K+1) ≠ 0)

/-- A uniform estimate for logarithmic denominators. -/
lemma logsmall {n : ℝ} (hn : 0 < n) : log n ≤ 2*√n := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hn)
  rw [log_sqrt hn.le] at h
  linarith
end LooseRamsey
end
