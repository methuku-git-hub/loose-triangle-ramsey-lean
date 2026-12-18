module

public import LooseRamsey.Grid

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Counting the allowed sets in a large subset of the array -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
variable {s d r : ℕ}

/-- Every choice of at most r-1 forbidden heights leaves at least M
vertices in a rich row or column. -/
def rich (r : ℕ) (S : Finset (W s d)) (i : Bool) (z : U s d) :=
  ∀ T : Finset (Fin (s^2)), T.card ≤ r-1 →
    s^d ≤ (S.filter fun x => row i x = z ∧ height i x ∉ T).card

def starts (r : ℕ) (S : Finset (W s d)) :=
  univ.filter fun p : Bool × W s d => p.2 ∈ S ∧ rich r S p.1 (row p.1 p.2)

lemma many_starts (S : Finset (W s d)) (r3 : 3 ≤ r)
    (big : 2*(r-1)^2*pop s d ≤ S.card) : pop s d ≤ (starts r S).card := by
  have pick (i : Bool) (z : U s d) :
      ∃ T : Finset (Fin (s^2)), T.card ≤ r-1 ∧
        (¬rich r S i z → (S.filter fun v => row i v = z ∧ height i v ∉ T).card ≤ s^d) := by
    by_cases h : rich r S i z
    · exact ⟨∅,by simp,fun hn => (hn h).elim⟩
    · unfold rich at h
      push Not at h
      obtain ⟨T,ht,he⟩ := h
      exact ⟨T,ht,fun _ => he.le⟩
  choose T hT tail using pick
  let C := univ.filter fun v : W s d => ∀ i, height i v ∈ T i (row i v)
  let B (i : Bool) (z : U s d) := S.filter fun v =>
    row i v = z ∧ height i v ∉ T i z ∧ ¬rich r S i z
  have ub (i : Bool) (z : U s d) : (B i z).card ≤ s^d := by
    by_cases h : rich r S i z
    · simp [B,h]
    · apply le_trans _ (tail i z h)
      apply card_le_card
      intro v hv
      obtain ⟨a,b,c,_⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨a,b,c⟩
  let E := univ.biUnion fun i => univ.biUnion (B i)
  have ue : E.card ≤ 2*pop s d := by
    have be (i) : (univ.biUnion (B i)).card ≤ pop s d := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun z _ => ub i z)).trans
      simp only [sum_const,smul_eq_mul,card_univ,cardU,pop,sq (s^d)]
      exact le_rfl
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => be i)).trans (by simp)
  have hh : S ⊆ C ∪ E ∪ (starts r S).image Prod.snd := by
    intro v hv
    by_cases h : ∀ i, height i v ∈ T i (row i v)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases hr : rich r S i (row i v)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,v),mem_filter.mpr ⟨mem_univ _,hv,hr⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨hv,rfl,hi,hr⟩⟩⟩))
  have cc : C.card ≤ (r-1)^2*pop s d := both T hT
  have bb := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cc ue)) card_image_le))
  have mul := Nat.mul_le_mul_right (pop s d) (Nat.pow_le_pow_left
    (by omega : 2 ≤ r-1) 2)
  rw [mul_assoc] at big
  omega

/-- Count pairs with a prescribed relation in both orders. -/
lemma double {X Y : Type} (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] :
    (∑ x ∈ A, (B.filter (R x)).card) = ∑ y ∈ B, (A.filter fun x => R x y).card := by
  simp_rw [card_filter]
  rw [sum_comm]

def choices (r : ℕ) (S e : Finset (W s d)) :=
  (candidates s d r).filter fun f => f ⊆ S ∧ e ⊆ f

lemma grow_choices (S : Finset (W s d)) (i : Bool) (z : U s d) (h : rich r S i z)
    (e : Finset (W s d)) (j : ℕ) (len : e.card + j = r) (sub : e ⊆ S)
    (key : ∀ x ∈ e, row i x = z) (inj : Set.InjOn (height i) (e : Set (W s d))) :
    (s^d)^j ≤ r^j * (choices r S e).card := by
  induction j generalizing e with
  | zero =>
    have a : Allowed r e := ⟨by omega,i,z,key,inj⟩
    have pos : 0 < (choices r S e).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,sub,Subset.rfl⟩⟩
    simpa using pos
  | succ j ih =>
    let D := S.filter fun x => row i x = z ∧ height i x ∉ e.image (height i)
    have size : s^d ≤ D.card := h _ (card_image_le.trans (by omega))
    let R (x : W s d) (f : Finset (W s d)) := x ∈ f
    have step (x) (hx : x ∈ D) :
        (s^d)^j ≤ r^j * ((choices r S e).filter (R x)).card := by
      obtain ⟨xs,xz,no⟩ := mem_filter.mp hx
      have xe : x ∉ e := fun h => no (mem_image_of_mem _ h)
      have new : Set.InjOn (height i) (↑(insert x e : Finset (W s d)) : Set (W s d)) := by
        intro u hu v hv eq
        rcases mem_insert.mp hu with a|a <;> rcases mem_insert.mp hv with b|b
        · exact a.trans b.symm
        · subst u; exact (no (mem_image.mpr ⟨v,b,eq.symm⟩)).elim
        · subst v; exact (no (mem_image.mpr ⟨u,a,eq⟩)).elim
        exact inj a b eq
      have eq : (choices r S e).filter (R x) = choices r S (insert x e) := by
        ext; simp only [choices,R,mem_filter,insert_subset_iff]; tauto
      rw [eq]
      exact ih _ (by rw [card_insert_of_notMem xe];omega) (insert_subset xs sub)
        (fun v hv => (mem_insert.mp hv).elim (fun eq => eq.symm ▸ xz) (key _)) new
    have bound (f) (hf : f ∈ choices r S e) : (D.filter fun x => R x f).card ≤ r := by
      have eq := (mem_filter.mp (mem_filter.mp hf).1).2.1
      exact (card_le_card (show (D.filter fun x => R x f) ⊆ f from fun _ m =>
        (mem_filter.mp m).2)).trans eq.le
    have u := sum_le_sum step
    rw [sum_const,smul_eq_mul,←mul_sum,double D _ R] at u
    have t := sum_le_sum bound
    rw [sum_const,smul_eq_mul] at t
    rw [pow_succ',pow_succ]
    exact (Nat.mul_le_mul_right _ size).trans (u.trans ((Nat.mul_le_mul_left _ t).trans_eq (by ring)))

lemma candidate_count (S : Finset (W s d)) (r3 : 3 ≤ r)
    (big : 2*(r-1)^2*pop s d ≤ S.card) :
    (s^d)^(r+1) ≤ 2*r^r * ((candidates s d r).filter (· ⊆ S)).card := by
  let B := (candidates s d r).filter (· ⊆ S)
  let R (p : Bool × W s d) (f : Finset (W s d)) := p.2 ∈ f
  have low (p) (hp : p ∈ starts r S) :
      (s^d)^(r-1) ≤ r^(r-1) * (B.filter (R p)).card := by
    obtain ⟨_,xs,h⟩ := mem_filter.mp hp
    have eq : B.filter (R p) = choices r S {p.2} := by
      ext; simp [B,R,choices,and_assoc]
    rw [eq]
    exact grow_choices S _ _ h _ _ (by rw [card_singleton];omega)
      (singleton_subset_iff.mpr xs) (by simp) (by simp)
  have up (e) (he : e ∈ B) : ((starts r S).filter fun p => R p e).card ≤ 2*r := by
    have sub : ((starts r S).filter fun p => R p e) ⊆ (univ : Finset Bool) ×ˢ e :=
      fun p hp => mem_product.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    exact (card_le_card sub).trans (by rw [card_product,card_univ,Fintype.card_bool,
      (mem_filter.mp (mem_filter.mp he).1).2.1])
  have v := sum_le_sum low
  rw [sum_const,smul_eq_mul,←mul_sum,double _ B R] at v
  have u := sum_le_sum up
  rw [sum_const,smul_eq_mul] at u
  have m := (Nat.mul_le_mul_right _ (many_starts S r3 big)).trans
    (v.trans (Nat.mul_le_mul_left _ u))
  unfold pop at m
  rw [←pow_add,show 2+(r-1)=r+1 by omega] at m
  apply m.trans_eq
  have eq : r^(r-1)*r = r^r := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  change _ = 2*r^r*B.card
  rw [←eq];ring

end Higher
end
