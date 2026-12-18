module

public import StatementReview

public section

/-! # Ramsey numbers of loose triangles versus cliques -/

namespace LooseRamsey
open Real

/-- Theorem 1.2. Both bounds on the least order forcing a red loose
triangle or a blue clique, for every fixed uniformity at least three. -/
theorem ramsey_bounds (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      IsLeast {n | Review.Forces r t n} (Review.number r t) ∧
      c * ((t:ℝ) * √t / √(log t)) < Review.number r t ∧
      (Review.number r t:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) := Review.all_uniformities r hr

/-- Theorem 1.3. Edges may have different sizes. -/
theorem independence_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Family W),
      1 < Fintype.card W → Rank H r → Free H →
      ∃ I : Finset W, Indept H I ∧
        c * (Fintype.card W : ℝ) ^ (2 / 3 : ℝ) *
          (log (Fintype.card W)) ^ (1 / 3 : ℝ) ≤ I.card := Review.independence r hr

/-- Theorem 3.1. Each vertex probability lies between zero and p. -/
theorem weighted_bound (V : Type) [Fintype V] [DecidableEq V] (H : Family V)
    (un : ∀ e ∈ H, e.card = 3) (fr : Free H) (p : ℝ) (pp : 0 < p) (p1 : p < 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ p) :
    ∃ I : Finset V, Indept H I ∧
      (1/10:ℝ) * ((∑ v, w v) - (∑ e ∈ H, ∏ v ∈ e, w v) / log (1/p)) ≤ I.card :=
  weighted un fr pp p1 hw

/-- Consequence of Theorem 3.1. Three times the number of triples
is the sum of the degrees. -/
theorem degree_bound (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (d : ℝ)
    (hd : 2 ≤ d) (avg : 3*(H.card:ℝ) ≤ Fintype.card V * d)
    (un : ∀ e ∈ H, e.card = 3) (fr : Free H) :
    ∃ I : Finset V, Indept H I ∧ (1/30:ℝ) * Fintype.card V * √(log d/d) ≤ I.card :=
  degree H d hd avg un fr

/-- Lemma 3.2. P consists of pairs and contains every pair of
codegree greater than K. -/
theorem selection_bound (V : Type) [Fintype V] [DecidableEq V] (H P : Family V)
    (r K : ℕ) (r3 : 3 ≤ r) (kr : r ≤ K) (ra : Rank H r) (pairs : ∀ e ∈ P, e.card = 2)
    (code : ∀ e : Finset V, e.card = 2 → e ∉ P → (H.filter (e ⊆ ·)).card ≤ K)
    (fr : Free (H ∪ P)) (p : ℝ) (pp : 0 < p) (p1 : p < 1) :
    ∃ I : Finset V, Indept H I ∧
      (1/10:ℝ) * (Fintype.card V * p -
        ((K:ℝ)+2)/(5*log (1/p)) * ∑ e ∈ H, p^e.card) ≤ I.card := by
  have ok : Permitted H P r K := ⟨r3,kr,ra.allowPairs,pairs,fr,code⟩
  have emp : Indept H ∅ := by
    intro e he sub
    have c := Finset.card_le_card sub
    rw [Finset.card_empty] at c
    have := (ra e he).1
    omega
  obtain ⟨I,ind,bd⟩ := maxInd H ⟨_,emp⟩
  refine ⟨I,ind,?_⟩
  have eq : inside H Finset.univ = H :=
    Finset.filter_true_of_mem (fun _ _ => Finset.subset_univ _)
  have k := selection ok ra bd Finset.univ pp p1
  rw [eq,Finset.card_univ] at k
  linarith only [k]

/-- Lemma 5.1. A vertex has a horizontal vector and a height on
each of two axes. A single axis works for the whole edge. -/
theorem array_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∃ H : Family (Bool → (Fin (12*r) → Fin s) × Fin (s^2)),
        Free H ∧ (∀ e ∈ H, e.card = r ∧ ∃ i : Bool,
          ∀ v ∈ e, ∀ w ∈ e, v ≠ w → (v i).1 = (w i).1 ∧ (v i).2 ≠ (w i).2) ∧
        ∀ S, Indept H S → S.card ≤ (2*(r-1)^2 + 1) * (s^(12*r))^2 := by
  refine ⟨Higher.limitSide r (12*r) + 1,?_⟩
  intro s hs
  obtain ⟨A⟩ := Higher.internal hr (by omega : 0 < s) (d:=12*r) rfl (by omega)
  refine ⟨A.H,?_,fun e he => ⟨A.size _ he,A.sep _ he⟩,fun S h => (A.ind S h).le⟩
  intro e he f hf g hg h
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h.1
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp h.2.2.1
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h.2.1
  apply A.free e he f hf g hg
  exact ⟨⟨x,by rw [←Finset.coe_inter,hx,Finset.coe_singleton]⟩,
    ⟨y,by rw [←Finset.coe_inter,hy,Finset.coe_singleton]⟩,
    ⟨z,by rw [Set.inter_comm,←Finset.coe_inter,hz,Finset.coe_singleton]⟩,
    by rw [←Finset.coe_inter,←Finset.coe_inter,h.2.2.2,Finset.coe_empty]⟩

/-- The general entropy inequality at the end of Section 3. Edges of
size two are allowed. When q v = 0 its entire summand is zero. -/
theorem entropy_bound (V : Type) [Fintype V] [DecidableEq V] (H P : Family V)
    (r K : ℕ) (r3 : 3 ≤ r) (kr : r ≤ K) (ra : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r)
    (pairs : ∀ e ∈ P, e.card = 2)
    (code : ∀ e : Finset V, e.card = 2 → e ∉ P → (H.filter (e ⊆ ·)).card ≤ K)
    (fr : Free (H ∪ P)) (z q : V → ℝ)
    (hz : ∀ v, 0 < z v ∧ z v ≤ 2 / (((K:ℝ)+2)*K*(r-1:ℝ)))
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (l : ℝ) (hl : 0 < l) :
    ∃ I : Finset V, Indept H I ∧
      (∑ v, q v * (1 + log (z v / q v))) - ((K:ℝ)+2) * (∑ e ∈ H, ∏ v ∈ e, q v)
        ≤ 2*l*I.card + 2*exp (-(l/2))*(∑ v, z v) := by
  have ok : Permitted H P r K := ⟨r3,kr,ra,pairs,fr,code⟩
  have emp : Indept H ∅ := by
    intro e he sub
    have c := Finset.card_le_card sub
    rw [Finset.card_empty] at c
    have := (ra e he).1
    omega
  obtain ⟨I,ind,bd⟩ := maxInd H ⟨_,emp⟩
  refine ⟨I,ind,?_⟩
  let d := ((K:ℝ)+2)*K*(r-1:ℝ)
  have rk : (3:ℝ) ≤ K := by exact_mod_cast r3.trans kr
  have rr : (3:ℝ) ≤ r := by exact_mod_cast r3
  have big : 2 ≤ d := by
    have kr1 : (1:ℝ) ≤ K := by linarith
    exact le_trans (by norm_num : (2:ℝ) ≤ 2*1*1)
      (mul_le_mul (mul_le_mul (by linarith : (2:ℝ) ≤ (K:ℝ)+2) kr1 (by norm_num)
        (by positivity)) (by linarith : (1:ℝ) ≤ (r:ℝ)-1) (by norm_num) (by positivity))
  have dp : 0 < d := by linarith
  have small : ((K:ℝ)+2)*K*(2/d)*(r-1:ℝ) ≤ 2 := by
    rw [mul_right_comm,show ((K:ℝ)+2)*K*(r-1:ℝ) = d from rfl,mul_div_cancel₀ _ dp.ne']
  have k := initial_bound ok bd (by positivity : (0:ℝ) < 2/d) ((div_le_one dp).mpr big)
    rfl (by positivity) small (by positivity : (0:ℝ) ≤ l/2) Finset.univ
    (zeta:=z) (q:=q) (fun v => (hz v).1) (fun v => (hz v).2)
    (fun v => (hq v).1) (fun v => (hq v).2)
  have eq : inside H Finset.univ = H :=
    Finset.filter_true_of_mem (fun _ _ => Finset.subset_univ _)
  have ent (v : V) : h (z v) (q v) = q v * (1 + log (z v / q v)) := by
    by_cases zero : q v = 0
    · simp [zero,h]
    rw [h,log_div (hz v).1.ne' zero]
    ring
  simp only [eq,ent,show 4*(l/2) = 2*l by ring] at k
  exact k

end LooseRamsey
