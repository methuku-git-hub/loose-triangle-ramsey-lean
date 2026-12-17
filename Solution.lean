module

public import LooseRamsey.Upper
public import LooseRamsey.Scales
public import LooseRamsey.CycleLower
public import LooseRamsey.UpperCycles
public import LooseRamsey.Berge
public section

/-!
# Ramsey numbers of loose cycles versus cliques

The eleven results selected for comparison. The proofs do not import Challenge.
-/

namespace LooseRamsey
open Real

/-- Theorem 1.2. For each r ≥ 3 the Ramsey number is at most a constant
depending only on r times t^(3/2) / √(log t), for all t ≥ 3. -/
theorem ramsey_upper (r : ℕ) (r3 : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      ∃ n : ℕ, (n:ℝ) ≤ C * ((t:ℝ) * √t / √(log t)) ∧
        ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
          ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := ramsey r r3

/-- Theorems 1.3 and 3.1. A loose-triangle-free hypergraph with edge sizes
from 3 to r has an independent set of size at least a positive constant
times n^(2/3) (log n)^(1/3). We cube the inequality and use D for the
reciprocal of the cubed constant. The proof works from n = 2 onwards. -/
theorem independence_bound (r : ℕ) (r3 : 3 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      1 < Fintype.card V → Rank H r → Free H →
      ∃ I : Finset V, Indept H I ∧
        (Fintype.card V:ℝ)^2 * log (Fintype.card V) < D * (I.card:ℝ)^3 := cubic r r3

/-- Theorem 1.4. For a 3-graph the condition 3 |H| ≤ n d bounds the average
degree by d. There is one absolute constant for all d ≥ 2. -/
theorem degree_bound :
    ∃ a : ℝ, 0 < a ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (d : ℝ),
      2 ≤ d → 3 * (H.card:ℝ) ≤ Fintype.card V * d → (∀ e ∈ H, e.card = 3) → Free H →
      ∃ I : Finset V, Indept H I ∧ a * Fintype.card V * √(log d / d) ≤ I.card := degree

/-- Theorem 10.1. For every sufficiently large t there is a 3-graph of the
indicated order with no loose triangle and no independent t-set.
We also assert the stronger exclusion Strong on that very same hypergraph. -/
theorem ramsey_lower :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        (1 / 2^19 : ℝ) * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = 3) ∧ Free H ∧ Strong H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := by
    classical
    obtain ⟨t₀,h⟩ := Fibers.lower_bound
    refine ⟨t₀,fun t ht => ?_⟩
    obtain ⟨V,f,hv,ex⟩ := h t ht
    exact ⟨V,f,inferInstance,hv,realize ex⟩

/-- Theorem 11.1. For each fixed r ≥ 3 we obtain the matching lower bound
for every sufficiently large integer t. Both the positive constant and
the threshold may depend on r. -/
theorem ramsey_lower_all (r : ℕ) (r3 : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        c * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : Family V, (∀ e ∈ H, e.card = r) ∧ Free H ∧
          ∀ S : Finset V, S.card = t → ¬ Indept H S := Higher.all_r r r3

/-- Theorem 1.8. The graph-density assumption is quantified over all
sufficiently large vertex counts. The two exclusions hold simultaneously. -/
theorem girth_transfer (r l : ℕ) (g c : ℝ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) (g0 : 0 < g) (g1 : g < 1)
    (hc : 0 < c)
    (graphs : ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*c*(N:ℝ)^((1:ℝ)+g) ≤ ∑ v, ((G v).card:ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, a * ((t:ℝ)/log t)^((1:ℝ)/(1-g)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := Stars.transfer r3 l4 g0 g1 hc graphs

/-- Graph input to Corollary 1.9. The integer a is the ceiling of
3(l-1)/2. The sum of the degrees counts each edge twice. -/
theorem graphs_of_large_girth (l a : ℕ) (hl : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∃ G : Fin N → Finset (Fin N), GirthAbove G (2*l) ∧
        2*(1/16:ℝ)*(N:ℝ)^((1:ℝ)+1/(a:ℝ)) ≤ ∑ v, ((G v).card:ℝ) := Girth.dense l a hl ha

/-- Corollary 1.9. The lower bound is unconditional for every fixed
uniformity r at least three and every fixed length l at least four. -/
theorem cycle_lower (r l a : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) (ha : a = (3*(l-1)+1)/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ N : ℕ, c * ((t:ℝ)/log t)^((a:ℝ)/(a-1:ℝ)) ≤ N ∧
      ∃ H : Family (Fin N), (∀ e ∈ H, e.card = r) ∧
        ¬NontrivialBerge H l ∧ ¬HasLoose H l ∧
        ∀ S : Finset (Fin N), S.card = t → ¬Indept H S := Girth.lower r l a r3 l4 ha

/-- Theorem 1.7. Mixed edge sizes from three to r are permitted. -/
theorem cycle_independence (r l : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
      Rank H r → ¬HasLoose H l → ∃ I : Finset V, Indept H I ∧
        c*(Fintype.card V:ℝ)^((1:ℝ)-1/l) ≤ I.card := Cyc.upper_independence r l r3 l4

/-- Theorem 1.6. The constant may depend on r and l, and works for every t ≥ 3. -/
theorem cycle_upper (r l : ℕ) (r3 : 3 ≤ r) (l4 : 4 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((l:ℝ)/(l-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬HasLoose H l →
        ∃ S : Finset (Fin n), S.card = t ∧ Indept H S :=
  Cyc.ramsey_of_indep r l r3 l4 (cycle_independence r l r3 l4)

/-- The upper bound for nontrivial Berge cycles, including length three. -/
theorem berge_upper (r l : ℕ) (r3 : 3 ≤ r) (l3 : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((l:ℝ)/(l-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬NontrivialBerge H l →
        ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := by
  by_cases h : l = 3
  · subst l
    exact Cyc.three r r3
  obtain ⟨C,p,u⟩ := cycle_upper r l r3 (by omega)
  refine ⟨C,p,?_⟩
  intro t ht
  obtain ⟨n,a,f⟩ := u t ht
  exact ⟨n,a,fun H m d => f H m (fun k => d (loose_berge l3 k))⟩

end LooseRamsey
