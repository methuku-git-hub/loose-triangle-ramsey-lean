module

public import LooseRamsey.Marking
public import LooseRamsey.Rounding

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # The common probability estimate -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}


lemma log_affine {a : ℝ} (ha : 5 ≤ a) : 3 * log a ≤ a := by
  have ap : 0 < a := by linarith
  have c : (5:ℝ) ≤ exp (5/3) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/3) 5)
    norm_num [sum_range_succ,Nat.factorial]
  have lc := log_le_log (by norm_num : (0:ℝ) < 5) c
  rw [log_exp] at lc
  have u := log_le_sub_one_of_pos (show 0 < a/5 by positivity)
  rw [log_div ap.ne' (by norm_num)] at u
  linarith

lemma choose_b (rr : (3:ℝ) ≤ r) (kr : (r:ℝ) ≤ K) (ka : a = K + 2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/15 ∧ a*K*b*(r-1:ℝ) ≤ 2 ∧ -a ≤ log b := by
  have k3 : (3:ℝ) ≤ K := rr.trans kr
  have big : 5 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have rp : (2:ℝ) ≤ (r:ℝ)-1 := by linarith
  let d := a*K*(r-1:ℝ)
  have lo : 30 ≤ d := by
    calc
      (30:ℝ) = 5*3*2 := by norm_num
      _ ≤ d := mul_le_mul (mul_le_mul big k3 (by norm_num) ap.le) rp
        (by norm_num) (by positivity)
  have dp : 0 < d := by linarith
  have hi : d ≤ a^3 := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : (K:ℝ) ≤ a) ap.le)
      (by linarith) (by linarith) (by positivity)
  refine ⟨2/d,by positivity,(div_le_iff₀ dp).mpr (by linarith),?_,?_⟩
  · rw [mul_right_comm,show a*K*(r-1:ℝ) = d from rfl,mul_div_cancel₀ _ dp.ne']
  · have z := log_le_log dp hi
    rw [log_pow] at z
    norm_num at z
    rw [log_div (by norm_num) dp.ne']
    linarith only [z,log_affine big,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

lemma shrink (H : Family V) (ra : Rank H r) (U : Finset V) (pp : 0 < p)
    {c : ℝ} (cp : 0 ≤ c) (c1 : c ≤ 1) :
    (∑ e ∈ inside H U, (c*p)^e.card) ≤ c^3 * ∑ e ∈ inside H U, p^e.card := by
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one cp c1 (ra e (mem_filter.mp he).1).1) (by positivity)

lemma start_entropy (pp : 0 < p) (b1 : b ≤ 1/15) (lb : -a ≤ log b)
    (big : 20*a ≤ log (1/p)) (ap : 0 < a) :
    2/5 * log (1/p) * p + 2*b*p ≤ h b (3/7*p) := by
  have l := log_nonpos (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num)
  rw [one_div,log_inv] at big ⊢
  rw [h,log_mul (by norm_num) pp.ne']
  linarith only [mul_le_mul_of_nonneg_right lb pp.le,mul_le_mul_of_nonneg_right big pp.le,
    mul_le_mul_of_nonneg_right l pp.le,mul_le_mul_of_nonneg_right b1 pp.le,pp,mul_pos ap pp]

/-- Entropy estimate on an arbitrary vertex set. The scale zeta v may
depend on v. Edges of size two are allowed up to this point. -/
lemma initial_bound (g : Permitted H P r K) (bd : Bounded H t)
    (bp : 0 < b) (b1 : b ≤ 1) (ka : a = K + 2) (ap : 0 < a)
    (small : a*K*b*(r-1:ℝ) ≤ 2) (lp : 0 ≤ L) (U : Finset V)
    {zeta q : V → ℝ} (hp : ∀ x, 0 < zeta x) (hb : ∀ x, zeta x ≤ b)
    (qp : 0 ≤ q) (q1 : q ≤ 1) :
    (∑ v ∈ U, h (zeta v) (q v)) - a*(∑ e ∈ inside H U, ∏ v ∈ e, q v)
      ≤ 4*L*t + 2*exp (-L)*(∑ v ∈ U, zeta v) := by
  obtain ⟨A,I,C,w,o⟩ := best_exists H P U zeta L a g.rank
  have f : Fixed H P U r K zeta b L a A I C w := ⟨o,g,ap,ka,bp,b1,hp,hb,small⟩
  have h0 : Legal H P U ∅ (inside H U) := by
    refine ⟨by simp,?_,?_,?_,?_⟩
    · exact fun _ he => (mem_filter.mp he).2.trans subset_union_left
    · intro e he
      rw [inter_eq_left.mpr (mem_filter.mp he).2]
      exact (g.rank _ (mem_filter.mp he).1).1
    · exact fun _ he => mem_union_left _ (mem_filter.mp he).1
    · intro e he sub
      rw [union_empty] at sub
      exact ⟨e,mem_filter.mpr ⟨he,sub⟩,Subset.rfl⟩
  have k := (o.opt U ∅ (inside H U) q h0 (Subset.refl _) qp q1).trans (f.maxBound bd lp)
  have eq : pen q U (inside H U) = ∑ e ∈ inside H U, ∏ v ∈ e, q v :=
    sum_congr rfl fun e he => by rw [wt,inter_eq_left.mpr (mem_filter.mp he).2]
  simpa only [phi,card_empty,Nat.cast_zero,mul_zero,zero_add,eq] using k

lemma start_value (g : Permitted H P r K) (bd : Bounded H t)
    (bp : 0 < b) (b1 : b ≤ 1) (ka : a = K + 2) (ap : 0 < a)
    (small : a*K*b*(r-1:ℝ) ≤ 2) (lp : 0 ≤ L) (U : Finset V)
    {q : ℝ} (qp : 0 ≤ q) (q1 : q ≤ 1) :
    (U.card:ℝ)*h b q - a*(∑ e ∈ inside H U, q^e.card) ≤ 4*L*t + 2*b*exp (-L)*U.card := by
  have k := initial_bound g bd bp b1 ka ap small lp U (zeta:=fun _ => b)
    (q:=fun _ => q) (fun _ => bp) (fun _ => le_rfl) (fun _ => qp) (fun _ => q1)
  simp only [sum_const,nsmul_eq_mul,prod_const] at k
  linarith only [k]

/-- Lemma 3.2 applied on an arbitrary induced vertex set. -/
theorem selection (g : Permitted H P r K) (ra : Rank H r) (bd : Bounded H t) (U : Finset V)
    (pp : 0 < p) (p1 : p < 1) :
    (U.card:ℝ)*p - ((K:ℝ)+2)/(5*log (1/p)) * (∑ e ∈ inside H U, p^e.card) ≤ 10*t := by
  let a : ℝ := K+2
  let L := log (1/p)
  let Q := ∑ e ∈ inside H U, p^e.card
  have ap : 0 < a := by unfold a; positivity
  have lp : 0 < L := log_pos ((one_lt_div pp).mpr p1)
  have qn : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  change (U.card:ℝ)*p - a/(5*L) * Q ≤ 10*t
  rcases le_total L (20*a) with small|big
  · have d := thin ra bd U (show 0 ≤ 1/10*p by positivity) (by linarith)
    have z := shrink H ra U pp (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    have coef : 1/100 ≤ a/(5*L) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right coef qn) _)
    unfold Q
    linarith only [z,d]
  · obtain ⟨b,bp,b1,cut,lb⟩ := choose_b (r:=r) (K:=K) (a:=a)
      (by exact_mod_cast g.r3) (by exact_mod_cast g.kr) rfl
    have k := start_value g bd bp (by linarith) rfl ap cut lp.le U
      (show 0 ≤ 3/7*p by positivity) (by linarith)
    have ep : exp (-L) = p := by unfold L; rw [one_div,log_inv,neg_neg,exp_log pp]
    rw [ep] at k
    have hs := mul_le_mul_of_nonneg_left (start_entropy pp b1 lb big ap) (Nat.cast_nonneg U.card)
    have sh := mul_le_mul_of_nonneg_left (shrink H ra U pp
      (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num)) ap.le
    change (U.card:ℝ)*(2/5*L*p+2*b*p) ≤ _ at hs
    rw [div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ (by positivity)]
    unfold Q at *
    linarith only [k,hs,sh,mul_nonneg ap.le qn]

end LooseRamsey
end

/-! # Weighted sampling in a 3-graph -/

open Finset Real
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}


def triplePairs (H : Family V) :=
  univ.filter fun e : Finset V => e.card = 2 ∧ 3 < (through H e).card

lemma smallEdge (un : ∀ e ∈ H, e.card = 3) {e : Finset V}
    (he : e ∈ H ∪ triplePairs H) : e.card ≤ 3 := by
  rcases mem_union.mp he with h|h
  · exact (un _ h).le
  · rw [(mem_filter.mp h).2.1]; decide

lemma rotate {e f g : Finset V} (tri : Loose e f g) : Loose f g e := by
  refine ⟨tri.2.2.1,by rw [inter_comm]; exact tri.1,by rw [inter_comm]; exact tri.2.1,?_⟩
  rw [inter_comm _ e,← inter_assoc]
  exact tri.2.2.2

lemma extendTriple (un : ∀ e ∈ H, e.card = 3) {e f g : Finset V}
    (he : e ∈ H ∪ triplePairs H) (hf : f.card ≤ 3) (hg : g.card ≤ 3)
    (tri : Loose e f g) : ∃ E ∈ H, Loose f g E := by
  rcases mem_union.mp he with eh|hp
  · exact ⟨e,eh,rotate tri⟩
  obtain ⟨two,many⟩ := (mem_filter.mp hp).2
  let Y := (f ∪ g) \ e
  have small : Y.card ≤ 3 := by
    have fu := card_union_add_card_inter f g
    have eq : e ∩ f ∩ (e ∩ g) = ∅ := by
      rw [show e ∩ f ∩ (e ∩ g) = e ∩ f ∩ g by ext; simp; tauto]
      exact tri.2.2.2
    have both := card_union_add_card_inter (e ∩ f) (e ∩ g)
    rw [eq,card_empty,tri.1,tri.2.1,← inter_union_distrib_left] at both
    have sm := card_sdiff_add_card_inter (f ∪ g) e
    rw [inter_comm] at sm
    have := tri.2.2.1
    unfold Y
    omega
  have good : ∃ E ∈ through H e, Disjoint E Y := by
    by_contra! no
    have bound := byCover (through H e) Y (fun y => {insert y e}) 1 (by
      intro E hE
      obtain ⟨y,ye,yy⟩ := not_disjoint_iff.mp (no _ hE)
      obtain ⟨h,s⟩ := mem_filter.mp hE
      have cnt := card_insert_of_notMem (mem_sdiff.mp yy).2
      have eq : insert y e = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨ye,s⟩) (by rw [un E h,cnt,two])
      exact ⟨y,yy,mem_singleton.mpr eq.symm⟩) (fun _ _ => (card_singleton _).le)
    omega
  obtain ⟨E,hE,d⟩ := good
  obtain ⟨eh,sub⟩ := mem_filter.mp hE
  have back (v : V) (ve : v ∈ E) (m : v ∈ f ∨ v ∈ g) : v ∈ e := by
    by_contra vn
    exact disjoint_left.mp d ve (mem_sdiff.mpr ⟨mem_union.mpr m,vn⟩)
  have ef : E ∩ f = e ∩ f := by
    ext v; simp only [mem_inter]
    exact ⟨fun h => ⟨back v h.1 (.inl h.2),h.2⟩,fun h => ⟨sub h.1,h.2⟩⟩
  have eg : E ∩ g = e ∩ g := by
    ext v; simp only [mem_inter]
    exact ⟨fun h => ⟨back v h.1 (.inr h.2),h.2⟩,fun h => ⟨sub h.1,h.2⟩⟩
  refine ⟨E,eh,rotate ?_⟩
  rw [Loose,ef,eg]
  exact tri

lemma triples_permitted (un : ∀ e ∈ H, e.card = 3) (fr : Free H) :
    Permitted H (triplePairs H) 3 3 := by
  refine ⟨le_rfl,le_rfl,fun e he => by rw [un _ he]; decide,
    fun _ h => (mem_filter.mp h).2.1,?_,?_⟩
  · intro e he f hf g hg tri
    obtain ⟨E,u,t₁⟩ := extendTriple un he (smallEdge un hf) (smallEdge un hg) tri
    obtain ⟨F,v,t₂⟩ := extendTriple un hf (smallEdge un hg) (un _ u).le t₁
    obtain ⟨G,z,t₃⟩ := extendTriple un hg (un _ u).le (un _ v).le t₂
    exact fr _ u _ v _ z t₃
  · intro e ec ne
    by_contra! large
    exact ne (mem_filter.mpr ⟨mem_univ _,ec,large⟩)

theorem weighted (un : ∀ e ∈ H, e.card = 3) (fr : Free H) (pp : 0 < p) (p1 : p < 1)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ p) :
    ∃ I : Finset V, Indept H I ∧
      (1/10:ℝ) * ((∑ v, w v) - (∑ e ∈ H, ∏ v ∈ e, w v) / log (1/p)) ≤ I.card := by
  have emp : Indept H ∅ := by
    intro e he sub
    have c := card_le_card sub
    rw [un _ he,card_empty] at c
    omega
  let F := univ.filter (Indept H)
  obtain ⟨I,hi,opt⟩ := exists_max_image F Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,emp⟩⟩
  have bd : Bounded H I.card := fun S h => opt _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨I,(mem_filter.mp hi).2,?_⟩
  obtain ⟨U,_,k⟩ := rounding (H:=H) (A:=univ) (w:=w) (1/log (1/p))
    (fun _ _ => subset_univ _) pp.le (fun v => (hw v).1) (fun v => (hw v).2)
  have t := selection (triples_permitted un fr) (fun e he => by simp [un e he]) bd U pp p1
  have eq : ((3:ℕ):ℝ)+2 = 5 := by norm_num
  rw [eq,show 5/(5*log (1/p)) = 1/log (1/p) by ring] at t
  have core := k.trans t
  simp only [score,pen,wt,inter_univ,div_mul_eq_mul_div,one_mul] at core
  linarith only [core]

end LooseRamsey
end
