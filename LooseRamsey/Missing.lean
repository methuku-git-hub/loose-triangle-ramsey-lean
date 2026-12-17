module
public import LooseRamsey.Close
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

/-- For this use of a pair, both starting vertices must work on the
same support. No ordering of the two vertices is fixed. -/
def Reach (J : Family V) (r l : ℕ) (p : Finset V) (v : V) (i : ℕ) :=
  ∀ Z : Finset V, Z.card ≤ 100*r*l → Disjoint p Z → v ∉ Z →
    ∃ A : Finset V, Disjoint A Z ∧ ∀ u ∈ p, Route J u v i A

def Miss (J : Family V) (r l : ℕ) (p q : Finset V) (i : ℕ) :=
  ∀ v ∈ q, ¬ Reach J r l p v i

lemma complementary (hc : NoCycle J l) (sz : ∀ e ∈ J, e.card ≤ r)
    (pq : Disjoint S T) (ct : T.card ≤ r)
    (sn : 2 ≤ n) (sm : 2 ≤ m) (eq : n+m=l) :
    Miss J r l S T n ∨ Miss J r l T S m := by
  by_contra! h
  unfold Miss at h
  push Not at h
  obtain ⟨⟨x,xt,rx⟩,⟨y,ys,ry⟩⟩ := h
  have cap : l*r ≤ 100*r*l := by
    rw [mul_assoc,mul_comm r]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have low : r ≤ l*r := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨A,d,p⟩ := rx (T.erase x) (((card_le_card (erase_subset _ _)).trans ct).trans
    (low.trans cap)) (Disjoint.mono_right (erase_subset _ _) pq) (notMem_erase _ _)
  have sep : Disjoint T (A \ {x,y}) := by
    apply disjoint_left.mpr
    intro z hz ha
    obtain ⟨u,v⟩ := mem_sdiff.mp ha
    exact disjoint_left.mp d u (mem_erase.mpr ⟨fun h => v (by simp [h]),hz⟩)
  obtain ⟨B,o,q⟩ := ry _ ((card_le_card sdiff_subset).trans
    (((p y ys).size sz).trans ((Nat.mul_le_mul_right _ (by omega : n ≤ l)).trans cap)))
    sep (by simp)
  apply hc.two (p y ys) (q x xt).rev sn sm eq
  intro v hv hy
  by_contra! ne
  exact disjoint_left.mp o hy (mem_sdiff.mpr ⟨hv,by simp [ne.1,ne.2]⟩)

def Choice (J : Family V) (r l : ℕ) (p q : Finset V) (i : ℕ) : Prop :=
  2 ≤ i ∧ i+2 ≤ l ∧ l ≤ i+1+l/2 ∧ Miss J r l p q i ∧
    (l%2 = 0 → i%2 = 1) ∧ (l%2 = 1 → ∀ j, 2 ≤ j → j+i < l → Miss J r l p q j)

theorem missing (hl : 5 ≤ l) (hc : NoCycle J l) (sz : ∀ e ∈ J, e.card ≤ r)
    (pq : Disjoint S T) (cs : S.card ≤ r) (ct : T.card ≤ r) :
    ∃ i, Choice J r l S T i ∨ Choice J r l T S i := by
  by_cases even : l%2 = 0
  · let i := if (l/2)%2 = 1 then l/2 else l/2-1
    have a : 2 ≤ i ∧ i%2 = 1 ∧ l ≤ i+1+l/2 ∧ i ≤ l/2 := by unfold i;split <;> omega
    rcases complementary hc sz pq ct a.1 (by omega : 2 ≤ l-i) (by omega) with ok|ok
    · exact ⟨i,.inl ⟨a.1,by omega,a.2.2.1,ok,fun _ => a.2.1,by omega⟩⟩
    exact ⟨l-i,.inr ⟨by omega,by omega,by omega,ok,by omega,by omega⟩⟩
  let D := (range (l-1)).filter (fun i =>
    2 ≤ i ∧ (Miss J r l S T i ∨ Miss J r l T S i))
  have m : l/2 ∈ D ∨ l-l/2 ∈ D := by
    rcases complementary hc sz pq ct (by omega : 2 ≤ l/2) (by omega : 2 ≤ l-l/2) (by omega)
      with ok|ok
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,.inl ok⟩)
    exact .inr (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,.inr ok⟩)
  have ne : D.Nonempty := m.elim (fun x => ⟨_,x⟩) (fun x => ⟨_,x⟩)
  let t := D.max' ne
  have le (i) (hi : i ∈ D) : i ≤ t := le_max' _ _ hi
  have lb : l ≤ t+1+l/2 := m.elim (fun h => by have := le _ h;omega)
    (fun h => by have := le _ h;omega)
  obtain ⟨u,z,w⟩ := mem_filter.mp (show t ∈ D from max'_mem _ _)
  have top := mem_range.mp u
  have short (j) (hj : 2 ≤ j) (p : j+t < l) : Miss J r l S T j ∧ Miss J r l T S j := by
    have no : ¬(Miss J r l S T (l-j) ∨ Miss J r l T S (l-j)) := fun h => by
      have e := le (l-j) (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h⟩)
      omega
    exact ⟨(complementary hc sz pq ct hj (by omega : 2 ≤ l-j) (by omega)).resolve_right
        (fun s => no (.inr s)),
      (complementary hc sz pq.symm cs hj (by omega : 2 ≤ l-j) (by omega)).resolve_right
        (fun s => no (.inl s))⟩
  refine ⟨t,w.imp (fun f => ⟨z,by omega,lb,f,by omega,fun _ j h p => (short j h p).1⟩)
    (fun f => ⟨z,by omega,lb,f,by omega,fun _ j h p => (short j h p).2⟩)⟩
end LooseRamsey.Cyc
