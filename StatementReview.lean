module

public import Solution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# From the finite hypergraph statements to the Ramsey number

This supplementary check imports the proofs. A coloring is a Boolean function
on finite sets, with red encoded by true. Only its values on r-sets are used.
The theorem all_uniformities gives both bounds on the least forcing order.
-/

set_option autoImplicit false
open Finset Real

namespace LooseRamsey.Review

/-- A red edge is an r-set assigned the value true. -/
def Red {n : ℕ} (r : ℕ) (color : Finset (Fin n) → Bool) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧ color e = true

/-- Every coloring of the r-sets gives a red loose triangle or a blue t-clique. -/
def Forces (r t n : ℕ) : Prop :=
  ∀ color : Finset (Fin n) → Bool,
    (∃ a b c, Red r color a ∧ Red r color b ∧ Red r color c ∧ Loose a b c) ∨
    ∃ S : Finset (Fin n), S.card = t ∧ ∀ e ⊆ S, e.card = r → color e = false

/-- The least forcing order. Existence in the range of interest is proved below. -/
noncomputable def number (r t : ℕ) : ℕ := sInf {n | Forces r t n}

/-- Use the red color class as the finite family of edges. -/
theorem of_independent {r t n : ℕ}
    (h : ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
      ∃ S : Finset (Fin n), S.card = t ∧ Indept H S) :
    Forces r t n := by
  classical
  intro color
  let H : Family (Fin n) := univ.filter (Red r color)
  have mem (e) : e ∈ H ↔ Red r color e := by simp [H]
  by_cases fr : Free H
  · obtain ⟨S,sc,ind⟩ := h H (fun e he => ((mem e).mp he).1) fr
    refine Or.inr ⟨S,sc,fun e sub er => Bool.eq_false_iff.mpr ?_⟩
    exact fun red => ind e ((mem e).mpr ⟨er,red⟩) sub
  · unfold Free at fr
    push Not at fr
    obtain ⟨a,ha,b,hb,c,hc,l⟩ := fr
    exact Or.inl ⟨a,b,c,(mem a).mp ha,(mem b).mp hb,(mem c).mp hc,l⟩

/-- Intersections, their sizes and the empty triple intersection survive relabeling. -/
lemma map_loose {n : ℕ} {V : Type} [DecidableEq V] (f : Fin n ↪ V)
    {a b c : Finset (Fin n)} (h : Loose a b c) :
    Loose (a.map f) (b.map f) (c.map f) := by
  unfold Loose
  simp only [← map_inter, card_map, h.1, h.2.1, h.2.2.1, h.2.2.2, map_empty,
    and_self]

/-- A counterexample on V rules out *every* forcing order at most |V|. -/
theorem below {r t n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (H : Family V)
    (unif : ∀ e ∈ H, e.card = r) (free : Free H)
    (hit : ∀ S : Finset V, S.card = t → ¬ Indept H S) (hn : Forces r t n) :
    Fintype.card V < n := by
  classical
  by_contra! le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using le)
  let color := fun e : Finset (Fin n) => decide (e.map f ∈ H)
  have red (e) (he : Red r color e) : e.map f ∈ H := of_decide_eq_true he.2
  rcases hn color with ⟨a,b,c,ha,hb,hc,l⟩ | ⟨S,sc,blue⟩
  · exact free _ (red a ha) _ (red b hb) _ (red c hc) (map_loose f l)
  · apply hit (S.map f) (by rw [card_map,sc])
    intro e he sub
    obtain ⟨u,hu,rfl⟩ := subset_map_iff.mp sub
    have ur : u.card = r := by simpa using unif _ he
    exact Bool.eq_false_iff.mp (blue u hu ur) (decide_eq_true he)

/-- The Ramsey number is attained and satisfies the fixed-uniformity upper bound. -/
theorem upper (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      IsLeast {n | Forces r t n} (number r t) ∧
      (number r t : ℝ) ≤ C * ((t : ℝ) * √t / √(log t)) := by
  obtain ⟨C,cp,h⟩ := ramsey_upper r hr
  refine ⟨C,cp,?_⟩
  intro t ht
  obtain ⟨n,b,H⟩ := h t ht
  have hn : n ∈ {k | Forces r t k} := of_independent H
  have least : IsLeast {k | Forces r t k} (number r t) :=
    ⟨Nat.sInf_mem ⟨n,hn⟩,fun _ hk => Nat.sInf_le hk⟩
  exact ⟨least,(Nat.cast_le.mpr (least.2 hn)).trans b⟩

/-- The order of magnitude for triples, with one threshold for the two bounds. -/
theorem triples :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      IsLeast {n | Forces 3 t n} (number 3 t) ∧
      (1 / 2^19 : ℝ) * ((t : ℝ) * √t / √(log t)) < number 3 t ∧
      (number 3 t : ℝ) ≤ C * ((t : ℝ) * √t / √(log t)) := by
  obtain ⟨C,cp,U⟩ := upper 3 le_rfl
  obtain ⟨t₁,L⟩ := ramsey_lower
  refine ⟨C,cp,max 3 t₁,?_⟩
  intro t ht
  obtain ⟨least,ub⟩ := U t (le_of_max_le_left ht)
  obtain ⟨V,_,_,lb,H,unif,free,_,hit⟩ := L t (le_of_max_le_right ht)
  have lt := below H unif free hit (show Forces 3 t (number 3 t) from least.1)
  exact ⟨least,lb.trans_lt (Nat.cast_lt.mpr lt),ub⟩

variable {V : Type}

/-- Missing size t is exactly the condition that every independent set is smaller. -/
theorem size_iff (H : Family V) (t : ℕ) :
    (∀ S : Finset V, S.card = t → ¬ Indept H S) ↔
    ∀ S : Finset V, Indept H S → S.card < t := by
  constructor
  · intro h S hS
    by_contra! ht
    obtain ⟨T,sub,ct⟩ := exists_subset_card_eq ht
    exact h T ct (fun e he inc => hS e he (inc.trans sub))
  · exact fun h S hs ind => (h S ind).ne hs

/-- In the stronger exclusion it suffices to quantify over distinct edges.
If edges repeat then one of the three witnesses is automatically common. -/
theorem strong_iff [DecidableEq V] (H : Family V) :
    Strong H ↔
    ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, e ≠ f → f ≠ g → g ≠ e →
      ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
      x ∈ e → y ∈ e → y ∈ f → z ∈ f → z ∈ g → x ∈ g →
      ∃ w ∈ ({x,y,z} : Finset V), w ∈ e ∧ w ∈ f ∧ w ∈ g := by
  constructor
  · exact fun h e he f hf g hg _ _ _ => h e he f hf g hg
  · intro h e he f hf g hg x y z xy yz zx xe ye yf zf zg xg
    by_cases ef : e = f
    · exact ⟨x,by simp,xe,ef ▸ xe,xg⟩
    by_cases fg : f = g
    · exact ⟨y,by simp,ye,yf,fg ▸ yf⟩
    by_cases ge : g = e
    · exact ⟨z,by simp,ge ▸ zg,zf,zg⟩
    exact h e he f hf g hg ef fg ge x y z xy yz zx xe ye yf zf zg xg

/-- The usual fractional powers in Theorem 3.1, for the same range as the cubed bound. -/
theorem independence (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Family W),
      1 < Fintype.card W → Rank H r → Free H →
      ∃ I : Finset W, Indept H I ∧
        c * (Fintype.card W : ℝ) ^ (2 / 3 : ℝ) *
          (log (Fintype.card W)) ^ (1 / 3 : ℝ) ≤ I.card := by
  obtain ⟨D,dp,main⟩ := independence_bound r hr
  refine ⟨D⁻¹ ^ (1 / 3 : ℝ),rpow_pos_of_pos (inv_pos.mpr dp) _,?_⟩
  intro W _ _ H hn ra fr
  obtain ⟨I,ind,lt⟩ := main W H hn ra fr
  refine ⟨I,ind,?_⟩
  have np : (1 : ℝ) < Fintype.card W := by exact_mod_cast hn
  have lp := log_pos np
  have root (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← rpow_mul_natCast hx]
    norm_num
  have sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    rw [← rpow_mul_natCast hx]
    norm_num
  by_contra! h
  have rev := pow_le_pow_left₀ (Nat.cast_nonneg _) h.le 3
  rw [mul_pow, mul_pow, root _ (inv_pos.mpr dp).le, sq _ (Nat.cast_nonneg _),
    root _ lp.le, mul_assoc] at rev
  exact (not_lt.mpr ((le_inv_mul_iff₀ dp).mp rev)) lt

/-- The sum of the vertex degrees in a 3-graph counts each edge three times. -/
theorem incidence_sum [Fintype V] [DecidableEq V] (H : Family V)
    (hu : ∀ e ∈ H, e.card = 3) :
    ∑ x : V, (H.filter (fun e => x ∈ e)).card = 3 * H.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ H, 3 := by
      apply sum_congr rfl
      intro e he
      rw [← card_filter]
      simpa using hu e he
    _ = _ := by simp [mul_comm]

/-- The degree bound with the average written as the sum of vertex degrees divided by n. -/
theorem average :
    ∃ a : ℝ, 0 < a ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Family W) (d : ℝ),
      0 < Fintype.card W → 2 ≤ d → (∀ e ∈ H, e.card = 3) → Free H →
      (↑(∑ x : W, (H.filter (fun e => x ∈ e)).card) : ℝ) / Fintype.card W ≤ d →
      ∃ I : Finset W, Indept H I ∧ a * Fintype.card W * √(log d / d) ≤ I.card := by
  obtain ⟨a,ap,h⟩ := degree_bound
  refine ⟨a,ap,?_⟩
  intro W _ _ H d hn hd hu fr av
  apply h W H d hd _ hu fr
  rw [incidence_sum H hu, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm d] at av
  simpa using av


/-- The matching bounds for the least red-blue forcing order for every r ≥ 3. -/
theorem all_uniformities (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      IsLeast {n | Forces r t n} (number r t) ∧
      c * ((t:ℝ) * √t / √(log t)) < number r t ∧
      (number r t:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) := by
  obtain ⟨C,cp,U⟩ := upper r hr
  obtain ⟨c,pc,t₁,L⟩ := ramsey_lower_all r hr
  refine ⟨c,C,pc,cp,max 3 t₁,?_⟩
  intro t ht
  obtain ⟨least,ub⟩ := U t (le_of_max_le_left ht)
  obtain ⟨V,_,_,lb,H,unif,free,hit⟩ := L t (le_of_max_le_right ht)
  have lt := below H unif free hit (show Forces r t (number r t) from least.1)
  exact ⟨least,lb.trans_lt (Nat.cast_lt.mpr lt),ub⟩

end LooseRamsey.Review
