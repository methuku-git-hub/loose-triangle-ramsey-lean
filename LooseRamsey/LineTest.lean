module

public import LooseRamsey.Fibers
public import LooseRamsey.LineCount

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

open Directions
variable {F : Type} [Field F] [Fintype F] {s d r : ℕ}
variable {e : Ix s d ↪ F} {X S : Finset (Vert F s d)} {l : Line F}

lemma paint_success (r3 : 3 ≤ r) (ps : 0 < s) (sub : X ⊆ S)
    (on : ∀ x ∈ X, On l x.1)
    (bd : ∀ p, (S.filter fun v => v.1 = p).card ≤ bound s d r)
    (size : X.card = 8*r*bound s d r)
    (c : Centers F (Fiber s d)) (h : c ∈ lucky l e X) :
    Fintype.card (Paint F s d r) ≤
      2 * (univ.filter fun g : Paint F s d r => Hit e S l (c,g)).card := by
  obtain ⟨j,nz,mem,unique⟩ := (mem_filter.mp h).2
  let K := bound s d r
  have rk : 0 < r := by omega
  have kp : 0 < K := by unfold K bound mult pop cost; positivity
  have colp : 0 < Fintype.card (Color s d r) := by
    rw [cardC];unfold gamma pop;have : 0 < r-1 := by omega
    positivity
  have colb : 2*r * Fintype.card (Color s d r) ≤ K := by
    rw [cardC,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  let Y := X.filter fun v => v.1 ≠ (cen l e c j).1
  have ysub : Y ⊆ S := (filter_subset _ _).trans sub
  have lim (p : Point F) : (Y.filter fun v => v.1 = p).card ≤ K := by
    apply le_trans _ (bd p)
    exact card_le_card fun v hv => mem_filter.mpr ⟨ysub (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have sy : (univ : Finset (I r)).card * (2*K) ≤ Y.card := by
    let p := (cen l e c j).1
    have small : (X.filter fun v => v.1=p).card ≤ K :=
      le_trans (card_le_card fun v hv =>
        mem_filter.mpr ⟨sub (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩) (bd p)
    have u : (X.filter fun v => v.1=p).card + Y.card = X.card :=
      card_filter_add_card_filter_not (s:=X) (fun v => v.1=p)
    rw [card_univ,Fintype.card_fin]
    change X.card = 8*r*K at size
    apply (Nat.mul_le_mul_right _ (Nat.sub_le r 1)).trans
    have v : K ≤ r*K := Nat.le_mul_of_pos_left _ rk
    nlinarith
  obtain ⟨A,m,apart⟩ := groups Prod.fst Y univ K kp lim sy
  let bad (i : I r) := missing (A i) loc (fun x => ticket j i x.2.2)
  have failure (i : I r) : 2*r*(bad i).card ≤ Fintype.card (Paint F s d r) := by
    apply misses _ _ _ _ colp (2*r) (by positivity) (colb.trans (m i (mem_univ _)).2)
    intro x y b g
    rw [←undo x,←undo y,b,ticket_inj j i g]
  let miss := univ.biUnion bad
  have prob : 2 * miss.card ≤ Fintype.card (Paint F s d r) := by
    have a := sum_le_sum (s:=univ) (fun i _ => failure i)
    rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    apply Nat.le_of_mul_le_mul_left _ rk
    rw [←mul_assoc,mul_comm r 2]
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans
      (a.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  let good := univ.filter fun g : Paint F s d r => Hit e S l (c,g)
  have cover : (univ : Finset (Paint F s d r)) ⊆ miss ∪ good := by
    intro g _
    by_cases badg : g ∈ miss
    · exact mem_union_left _ badg
    have all (i) : ∃ v ∈ A i, g (loc v) = ticket j i v.2.2 := by
      by_contra! hh
      apply badg
      refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
      simp only [bad,missing,mem_filter,mem_univ,true_and]
      exact hh
    choose v hv hit using all
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,nz,j,sub mem,v,?_,?_⟩)
    · intro i
      obtain ⟨mi,ne⟩ := mem_filter.mp ((m i (mem_univ _)).1 (hv i))
      refine ⟨sub mi,on _ mi,?_,hit i⟩
      intro k eq
      exact ne (eq.symm.trans (congrArg (fun a => (cen l e c a).1) (unique k _ mi eq)))
    · intro i t eq
      exact Classical.byContradiction fun ne =>
        apart i (mem_univ _) t (mem_univ _) ne _ (hv i) _ (hv t) eq
  have a := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at a
  change _ ≤ 2*good.card
  omega

lemma line_success (r3 : 3 ≤ r) (ps : 0 < s)
    (bd : ∀ p, (S.filter fun v => v.1 = p).card ≤ bound s d r)
    (size : 8*r*bound s d r ≤ (onLine Prod.fst S l).card)
    (small : 2*(number s d * (8*r*bound s d r)+1) ≤ Fintype.card F) :
    8*r*bound s d r * number s d * Fintype.card F * Fintype.card (Paint F s d r) ≤
      4 * (univ.filter fun w : Draw F s d r => Hit e S l w).card := by
  obtain ⟨X,sub,sz⟩ := exists_subset_card_eq size
  have xs : X ⊆ S := sub.trans (filter_subset _ _)
  have on (x) (h : x ∈ X) := (mem_filter.mp (sub h)).2
  have c := centers l e X on (by rw [sz,cardIx];exact small)
  rw [sz,cardIx] at c
  let T := univ.filter fun w : Draw F s d r => Hit e S l w
  let N (a : Centers F (Fiber s d)) := univ.filter fun g : Paint F s d r => Hit e S l (a,g)
  have inj (a) : (N a).card ≤ (T.filter fun u => u.1=a).card := by
    apply card_le_card_of_injOn (fun g => (a,g))
    · intro g h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
    exact fun x _ y _ eq => congrArg Prod.snd eq
  have b := sum_le_sum (s:=lucky l e X) fun a ha =>
    (paint_success r3 ps xs on bd sz a ha).trans (Nat.mul_le_mul_left 2 (inj a))
  rw [sum_const,smul_eq_mul,←mul_sum,sum_card_fiberwise_eq_card_filter] at b
  have b' : (lucky l e X).card * Fintype.card (Paint F s d r) ≤ 2*T.card := by
    apply b.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx
    exact hx.1
  apply (Nat.mul_le_mul_right _ c).trans
  rw [mul_assoc 2]
  exact (Nat.mul_le_mul_left 2 b').trans (by rw [←mul_assoc];exact le_rfl)


lemma density {Ω : Type} [Fintype Ω] (hit : Ω → Prop) [DecidablePred hit]
    (p : ℝ) (pop : 0 < (Fintype.card Ω:ℝ))
    (lo : p * Fintype.card Ω ≤ (univ.filter hit).card) :
    (∑ x, if hit x then (0:ℝ) else 1 / (Fintype.card Ω:ℝ)) ≤ 1 - p := by
  have eq (x) : (if hit x then (0:ℝ) else 1 / (Fintype.card Ω:ℝ)) =
      1/(Fintype.card Ω:ℝ) - (if hit x then 1 else 0) * (1/(Fintype.card Ω:ℝ)) := by
    split <;> simp
  simp_rw [eq]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_mul,sum_boole,
      mul_one_div,mul_one_div,div_self pop.ne']
  exact sub_le_sub_left ((le_div_iff₀ pop).mpr lo) _

lemma paintPos (r3 : 3 ≤ r) (ps : 0 < s) :
    0 < Fintype.card (Paint F s d r) := by
  rw [Fintype.card_fun,cardC]
  have : 0 < r-1 := by omega
  unfold gamma pop;positivity

lemma posDraw (r3 : 3 ≤ r) (ps : 0 < s) :
    0 < (Fintype.card (Draw F s d r):ℝ) := by
  have := paintPos (F:=F) (d:=d) r3 ps
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,cardFiber]
  unfold pop;positivity

lemma line_test (e : Ix s d ↪ F) (r3 : 3 ≤ r) (ps : 0 < s)
    (bd : ∀ p, (S.filter fun v => v.1 = p).card ≤ bound s d r)
    (size : 8*(r:ℝ)*bound s d r ≤ (onLine Prod.fst S l).card)
    (small : 2*(number s d * (8*r*bound s d r)+1) ≤ Fintype.card F) :
    (∑ w : Draw F s d r, if Hit e S l w then (0:ℝ) else 1 / (Fintype.card (Draw F s d r):ℝ))
      ≤ 1 - (1/2)*(4*r*bound s d r*((pop s d:ℝ)^2*(s^4:ℕ)))/
        (qR F*((pop s d:ℝ)*(s^4:ℕ)^2)) := by
  apply density _ _ (posDraw r3 ps)
  have raw := line_success (e:=e) (l:=l) r3 ps bd (by exact_mod_cast size) small
  let good := (univ.filter fun w : Draw F s d r => Hit e S l w).card
  have lo : 8*(r:ℝ)*bound s d r * number s d * qR F * Fintype.card (Paint F s d r)
      ≤ 4*(good:ℝ) := by unfold qR good;exact_mod_cast raw
  apply (le_trans _ ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (lo.trans (mul_comm _ _).le)))
  apply le_of_eq
  rw [Fintype.card_prod (Centers F (Fiber s d)),Fintype.card_prod F (F × Fiber s d),
    Fintype.card_prod F (Fiber s d),cardFiber]
  have qp : 0 < qR F := by unfold qR;positivity
  have dp : 0 < (pop s d:ℝ) := by unfold pop; positivity
  unfold number qR
  push_cast
  field_simp
  ring
end Higher
