module

public import LooseRamsey.Chance
public import LooseRamsey.GridTriangles
public import LooseRamsey.Rounding

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Independent sampling of allowed edges followed by deletion -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Chance LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
lemma coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]

def three (a : Triple V) : Family V := {a.1,a.2.1,a.2.2}

lemma card_three {H : Family V} (un : ∀ e ∈ H, e.card = r) (r3 : 3 ≤ r)
    (a : Triple V) (m : a ∈ triangles H) : (three a).card = 3 := by
  obtain ⟨m,t⟩ := mem_filter.mp m
  obtain ⟨u,z⟩ := mem_product.mp m
  obtain ⟨v,_⟩ := mem_product.mp z
  have ne {e f : Finset V} (eh : e ∈ H) (j : (e ∩ f).card = 1) : e ≠ f := by
    rintro rfl
    rw [inter_self,un _ eh] at j
    omega
  exact card_eq_three.mpr ⟨_,_,_,ne u t.1,ne u t.2.1,ne v t.2.2.1,rfl⟩

theorem alteration (H : Family V) (un : ∀ e ∈ H, e.card = r) (r3 : 3 ≤ r)
    (m b : ℕ) (mp : 0 < m) (p : ℝ) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (holes : ∀ S : Finset V, S.card = m →
      (Fintype.card V:ℝ)^m * exp (-((inside H S).card*p)) ≤ 1/2)
    (few : ((triangles H).card:ℝ) * p^3 < b/2) :
    ∃ G ⊆ H, Free G ∧ ∀ S, Indept G S → S.card < m + b := by
  let B := (univ : Finset V).powersetCard m
  let E (S : Finset V) (f : Finset V → Bool) := ∀ e ∈ inside H S, f e = false
  let D (a : Triple V) (f : Finset V → Bool) := ∀ e ∈ three a, f e = true
  let w := prodWt (fun _ : Finset V => coin p)
  have wn (f) : 0 ≤ w f := by
    apply prod_nonneg
    intro e _
    change 0 ≤ coin p (f e)
    unfold coin; split; exact pp; exact sub_nonneg.mpr p1
  have norm : ∑ f, w f = 1 := by
    change (∑ f : Finset V → Bool, ∏ e, coin p (f e)) = 1
    rw [← Fintype.prod_sum (fun _ : Finset V => coin p)]
    simp only [coin_sum,prod_const_one]
  have small : (∑ S ∈ B, prob w (E S)) ≤ 1/2 := by
    rcases B.eq_empty_or_nonempty with eq|ne
    · rw [eq,sum_empty]; norm_num
    obtain ⟨S,hS,top⟩ := exists_max_image B (fun T => prob w (E T)) ne
    apply (sum_le_sum top).trans
    rw [sum_const,nsmul_eq_mul]
    apply le_trans _ (holes S (mem_powersetCard.mp hS).2)
    apply mul_le_mul _ _ (prob_nonneg wn _) (by positivity)
    · exact_mod_cast (show B.card ≤ Fintype.card V ^ m by
        unfold B; rw [card_powersetCard,card_univ]; exact Nat.choose_le_pow _ _)
    · have k := box_on (fun _ : Finset V => coin p) (fun _ => coin_sum p) (inside H S)
        (fun _ b => b = false)
      have h : prob (coin p) (fun b => b = false) = 1-p := by simp [prob,coin]
      simp only [h,prod_const] at k
      exact k.trans_le (Fibers.avoid p1 _)
  have tri : (∑ a ∈ triangles H, prob w (D a)) < b/2 := by
    apply lt_of_eq_of_lt _ few
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro a ha
    have k := box_on (fun _ : Finset V => coin p) (fun _ => coin_sum p) (three a)
      (fun _ b => b = true)
    have h : prob (coin p) (fun b => b = true) = p := by simp [prob,coin]
    simp only [h,prod_const,card_three un r3 a ha] at k
    exact k
  obtain ⟨f,good,limit⟩ := avoid_few wn norm B E (triangles H) D b
    (by linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg b),tri])
  let J := H.filter (fun e => f e = true)
  let del := ((triangles H).filter (fun a => D a f)).image Prod.fst
  have bd : Bounded J (m-1) := by
    intro S ind
    by_contra! lt
    obtain ⟨X,sub,len⟩ := exists_subset_card_eq (by omega : m ≤ S.card)
    apply good X (mem_powersetCard.mpr ⟨subset_univ _,len⟩)
    intro e he
    obtain ⟨eh,ex⟩ := mem_filter.mp he
    exact Bool.eq_false_iff.mpr (fun eq => ind e (mem_filter.mpr ⟨eh,eq⟩) (ex.trans sub))
  refine ⟨J \ del,sdiff_subset.trans (filter_subset _ _),?_,?_⟩
  · intro e he u hu v hv t
    obtain ⟨ee,out⟩ := mem_sdiff.mp he
    obtain ⟨eh,ef⟩ := mem_filter.mp ee
    obtain ⟨uh,uf⟩ := mem_filter.mp (mem_sdiff.mp hu).1
    obtain ⟨vh,vf⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    apply out
    have tm : (e,u,v) ∈ triangles H := mem_filter.mpr
      ⟨mem_product.mpr ⟨eh,mem_product.mpr ⟨uh,vh⟩⟩,t⟩
    refine mem_image.mpr ⟨(e,u,v),mem_filter.mpr ⟨tm,?_⟩,rfl⟩
    intro g hg
    simp only [three,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl <;> assumption
  · intro S hs
    have sub : inside J S ⊆ del := by
      intro e he
      obtain ⟨ej,es⟩ := mem_filter.mp he
      exact Classical.byContradiction (fun no => hs e (mem_sdiff.mpr ⟨ej,no⟩) es)
    have top : (inside J S).card < b := by
      apply lt_of_le_of_lt ((card_le_card sub).trans card_image_le)
      convert limit using 1
      congr
    have ra : Rank J r := fun e he => by rw [un e (mem_filter.mp he).1];exact ⟨r3,le_rfl⟩
    have := alter ra bd S
    omega

end Higher
end
