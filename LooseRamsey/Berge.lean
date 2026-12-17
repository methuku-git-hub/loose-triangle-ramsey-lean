module

public import LooseRamsey.Cycles
public import LooseRamsey.Upper
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Three-edge cycles in the two conventions
-/

open Real Finset
open scoped Classical
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {H : Family V}

/-- Orient the three successive intersections of a loose triangle. -/
lemma triangle_berge (no : ¬NontrivialBerge H 3) : Free H := by
  intro a ha b hb c hc L
  obtain ⟨x,hx⟩ := card_eq_one.mp L.1
  obtain ⟨y,hy⟩ := card_eq_one.mp L.2.1
  obtain ⟨z,hz⟩ := card_eq_one.mp L.2.2.1
  have data {S T : Finset V} {u} (eq : S ∩ T = {u}) : u ∈ S ∧ u ∈ T :=
    mem_inter.mp (by rw [eq];simp)
  have none (v) (i : v ∈ a) (j : v ∈ b) (k : v ∈ c) : False := by
    have m : v ∈ a ∩ b ∩ c := mem_inter.mpr ⟨mem_inter.mpr ⟨i,j⟩,k⟩
    rw [L.2.2.2] at m
    exact notMem_empty _ m
  obtain ⟨xa,xb⟩ := data hx
  obtain ⟨ya,yc⟩ := data hy
  obtain ⟨zb,zc⟩ := data hz
  have xy : x ≠ y := fun e => none x xa xb (e.symm ▸ yc)
  have xz : x ≠ z := fun e => none x xa xb (e.symm ▸ zc)
  have yz : y ≠ z := fun e => none y ya (e.symm ▸ zb) yc
  have ab : a ≠ b := fun e => none y ya (e ▸ ya) yc
  have ac : a ≠ c := fun e => none x xa xb (e ▸ xa)
  have bc : b ≠ c := fun e => none x xa xb (e ▸ xb)
  let F := fun v => if v=x then a else if v=y then c else b
  let G := fun v => if v=x then b else if v=y then a else c
  let C : Family V := {a,b,c}
  let X : Finset V := {x,y,z}
  refine no ⟨C,X,F,G,⟨insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),
    card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩,card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩,?_,?_⟩,?_⟩
  · intro v m
    simp only [X,mem_insert,mem_singleton] at m
    rcases m with m|m|m <;> subst v <;>
      simp [C,F,G,xy.symm,xz.symm,yz.symm,xa,xb,ya,yc,zb,zc,ab,ac.symm,bc]
  · intro T s n d
    by_contra! k
    have p : a ∈ T → b ∈ T := by simpa [F,G] using k x (by simp [X])
    have q : c ∈ T → a ∈ T := by simpa [F,G,xy.symm] using k y (by simp [X])
    have r : b ∈ T → c ∈ T := by simpa [F,G,xz.symm,yz.symm] using k z (by simp [X])
    obtain ⟨v,i⟩ := n
    have m := s i
    simp only [C,mem_insert,mem_singleton] at m
    have u : a ∈ T := by grind
    exact d (Subset.antisymm s (insert_subset u (insert_subset (p u) (singleton_subset_iff.mpr (r (p u))))))
  intro v
  by_contra! k
  exact none v (k a (by simp [C])) (k b (by simp [C])) (k c (by simp [C]))

lemma three (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t → ∃ n : ℕ, (n:ℝ) ≤ C*(t:ℝ)^((3:ℝ)/(3-1:ℝ)) ∧
      ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → ¬NontrivialBerge H 3 →
        ∃ S, S.card = t ∧ Indept H S := by
  obtain ⟨C,p,h⟩ := ramsey r hr
  have z : 0 < log 3 := log_pos (by norm_num)
  refine ⟨C/√(log 3),by positivity,?_⟩
  intro t ht
  obtain ⟨n,a,b⟩ := h t ht
  refine ⟨n,a.trans ?_,fun H i j => b H i (triangle_berge j)⟩
  have t3 : (3:ℝ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℝ) := by linarith
  have u := sqrt_le_sqrt (log_le_log (by norm_num) t3)
  rw [show (3:ℝ)/(3-1:ℝ) = 1+1/2 by norm_num,Real.rpow_add tp,rpow_one,←sqrt_eq_rpow]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ (t:ℝ)*√t) (by positivity) u) p.le)
  exact le_of_eq (by ring)

end LooseRamsey.Cyc
