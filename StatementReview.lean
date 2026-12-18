module

public import LooseRamsey.Upper
public import LooseRamsey.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# From the finite hypergraph statements to the Ramsey number

A coloring is a Boolean function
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
  obtain ⟨C,cp,h⟩ := ramsey r hr
  refine ⟨C,cp,?_⟩
  intro t ht
  obtain ⟨n,b,H⟩ := h t ht
  have hn : n ∈ {k | Forces r t k} := of_independent H
  have least : IsLeast {k | Forces r t k} (number r t) :=
    ⟨Nat.sInf_mem ⟨n,hn⟩,fun _ hk => Nat.sInf_le hk⟩
  exact ⟨least,(Nat.cast_le.mpr (least.2 hn)).trans b⟩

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


/-- The usual fractional powers in Theorem 1.3, for the same range as the cubed bound. -/
theorem independence (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Family W),
      1 < Fintype.card W → Rank H r → Free H →
      ∃ I : Finset W, Indept H I ∧
        c * (Fintype.card W : ℝ) ^ (2 / 3 : ℝ) *
          (log (Fintype.card W)) ^ (1 / 3 : ℝ) ≤ I.card := by
  obtain ⟨D,dp,main⟩ := cubic r hr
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

/-- The matching bounds for the least red-blue forcing order for every r ≥ 3. -/
theorem all_uniformities (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      IsLeast {n | Forces r t n} (number r t) ∧
      c * ((t:ℝ) * √t / √(log t)) < number r t ∧
      (number r t:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) := by
  obtain ⟨C,cp,U⟩ := upper r hr
  obtain ⟨c,pc,t₁,L⟩ := Higher.all_r r hr
  refine ⟨c,C,pc,cp,max 3 t₁,?_⟩
  intro t ht
  obtain ⟨least,ub⟩ := U t (le_of_max_le_left ht)
  obtain ⟨V,_,_,lb,H,unif,free,hit⟩ := L t (le_of_max_le_right ht)
  have lt := below H unif free hit (show Forces r t (number r t) from least.1)
  exact ⟨least,lb.trans_lt (Nat.cast_lt.mpr lt),ub⟩

end LooseRamsey.Review
