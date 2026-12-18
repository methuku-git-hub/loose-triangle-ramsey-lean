module

public import LooseRamsey.Structure
public import LooseRamsey.Grid

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! # Counting loose triangles before deletion -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open LooseRamsey
variable {s d r : ℕ}

lemma candidates_through (T : Finset (W s d)) (ne : T.Nonempty) (r : ℕ) :
    (through (candidates s d r) T).card ≤ 2*(s^d*s^4)^(r-T.card) := by
  obtain ⟨x,hx⟩ := ne
  let small (i : Bool) := (univ.filter fun y : W s d => row i y = row i x).powersetCard (r-T.card)
  let B (i : Bool) := (small i).image fun a => a ∪ T
  have eq : 2 = (univ : Finset Bool).card := by simp
  conv_rhs => lhs; rw [eq]
  apply byCover _ _ B
  · intro e he
    obtain ⟨m,te⟩ := mem_filter.mp he
    obtain ⟨size,i,z,line,_⟩ := (mem_filter.mp m).2
    refine ⟨i,mem_univ _,mem_image.mpr ⟨e \ T,mem_powersetCard.mpr
      ⟨?_,by rw [card_sdiff_of_subset te,size]⟩,sdiff_union_of_subset te⟩⟩
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(line y (mem_sdiff.mp hy).1).trans (line x (te hx)).symm⟩
  · intro i _
    apply card_image_le.trans
    unfold small; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (row_size i _) _)

abbrev Triple (V : Type) := Finset V × Finset V × Finset V
def triangles {V : Type} [DecidableEq V] (H : Family V) :=
  (H ×ˢ H ×ˢ H).filter fun a => LooseRamsey.Loose a.1 a.2.1 a.2.2

lemma lastChoices {V : Type} [DecidableEq V] {H : Family V} {e f : Finset V}
    (he : e.card = r) (hf : f.card = r) {k : ℕ}
    (code : ∀ x y : V, x ≠ y → (through H {x,y}).card ≤ k) :
    (H.filter (LooseRamsey.Loose e f)).card ≤ r^2 * k := by
  have eq : (e ×ˢ f).card = r^2 := by rw [card_product,he,hf,sq]
  rw [←eq]
  apply byCover _ _ (fun p => if p.1 ≠ p.2 then through H {p.1,p.2} else ∅)
  · intro g h
    obtain ⟨hg,_,ee,ff,none⟩ := mem_filter.mp h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ g).card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (f ∩ g).card by omega)
    obtain ⟨xe,xg⟩ := mem_inter.mp hx
    obtain ⟨yf,yg⟩ := mem_inter.mp hy
    have ne : x ≠ y := by
      intro eq
      have t := mem_inter.mpr ⟨mem_inter.mpr ⟨xe,eq.symm ▸ yf⟩,xg⟩
      rw [none] at t
      exact notMem_empty _ t
    refine ⟨(x,y),mem_product.mpr ⟨xe,yf⟩,?_⟩
    rw [ite_eq_left ne]
    exact mem_filter.mpr ⟨hg,insert_subset_iff.mpr ⟨xg,singleton_subset_iff.mpr yg⟩⟩
  · intro p _
    split
    · exact code _ _ (by assumption)
    · simp

lemma triangle_estimate {V : Type} [Fintype V] [DecidableEq V] {H : Family V}
    (un : ∀ e ∈ H, e.card = r) {j k : ℕ}
    (deg : ∀ x : V, (through H {x}).card ≤ j)
    (code : ∀ x y : V, x ≠ y → (through H {x,y}).card ≤ k) :
    (triangles H).card ≤ Fintype.card V * (j^2 * (r^2*k)) := by
  let A (x : V) := through H {x} ×ˢ through H {x}
  let B (p : Finset V × Finset V) :=
    (H.filter (LooseRamsey.Loose p.1 p.2)).image fun g => (p.1,p.2,g)
  let C (x : V) := (A x).biUnion B
  rw [← card_univ]
  apply byCover _ _ C
  · rintro ⟨e,f,g⟩ h
    obtain ⟨m,t⟩ := mem_filter.mp h
    obtain ⟨em,fg⟩ := mem_product.mp m
    obtain ⟨fm,gm⟩ := mem_product.mp fg
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ f).card by rw [t.1];decide)
    obtain ⟨xe,xf⟩ := mem_inter.mp hx
    exact ⟨x,mem_univ _,mem_biUnion.mpr ⟨(e,f),mem_product.mpr
      ⟨mem_filter.mpr ⟨em,singleton_subset_iff.mpr xe⟩,
       mem_filter.mpr ⟨fm,singleton_subset_iff.mpr xf⟩⟩,
      mem_image.mpr ⟨g,mem_filter.mpr ⟨gm,t⟩,rfl⟩⟩⟩
  · intro x _
    have ca : (A x).card ≤ j^2 := by unfold A; rw [card_product,sq]; exact Nat.mul_le_mul (deg x) (deg x)
    have per (p) (h : p ∈ A x) : (B p).card ≤ r^2*k := by
      obtain ⟨e,f⟩ := mem_product.mp h
      exact card_image_le.trans (lastChoices (un _ (mem_filter.mp e).1) (un _ (mem_filter.mp f).1) code)
    exact card_biUnion_le.trans ((sum_le_sum per).trans (by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ca))

lemma triangle_count (r : ℕ) (s d : ℕ) :
    (triangles (candidates s d r)).card ≤
      (pop s d*s^4) * ((2*(s^d*s^4)^(r-1))^2 * (r^2*(2*(s^d*s^4)^(r-2)))) := by
  rw [← cardW]
  apply triangle_estimate (fun _ he => (mem_filter.mp he).2.1)
  · intro x
    simpa only [card_singleton] using candidates_through {x} (singleton_nonempty x) r
  · intro x y ne
    simpa only [card_pair ne] using candidates_through {x,y} (by simp) r

end Higher
end
