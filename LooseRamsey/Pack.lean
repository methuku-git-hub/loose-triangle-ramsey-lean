module
public import LooseRamsey.BlockSample
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V]
  {H : Family V} {start : Finset V → V} {S : Finset V}
  {b C t k a : ℕ}

def CanPay (H : Family V) (start : Finset V → V) (b C : ℕ)
    (S U : Finset V) : Prop :=
  ∃ W, W ⊆ U ∧ W.Nonempty ∧ U.card ≤ C*W.card ∧ Ready H start S W b C

lemma harvest (P : Finset V → Prop)
    (step : ∀ U, P U → U ⊆ S → CanPay H start b C S U) (M : Finset V) (sub : M ⊆ S) :
    ∃ (T : Finset V) (B : Family V), T ⊆ M ∧ (∀ U, P U → ¬U ⊆ T) ∧
      (∀ W ∈ B, W.Nonempty ∧ W ⊆ M ∧ Ready H start S W b C) ∧
      (∀ W ∈ B, ∀ W' ∈ B, ∀ x ∈ W, x ∈ W' → W = W') ∧
      M.card ≤ T.card + C*(∑ W ∈ B, W.card) := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases ex : ∃ U, P U ∧ U ⊆ M
    case neg =>
      push Not at ex
      exact ⟨M,∅,Subset.rfl,ex,by simp,by simp,by simp⟩
    obtain ⟨U,hu,s⟩ := ex
    obtain ⟨W,w,n,c,z⟩ := step U hu (s.trans sub)
    obtain ⟨v,hv⟩ := n
    have lt : M \ U ⊂ M := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨v,s (w hv),fun k => (mem_sdiff.mp k).2 (w hv)⟩
    obtain ⟨T,B,m,bad,cov,sep,size⟩ := ih _ lt (sdiff_subset.trans sub)
    have out (A : Finset V) (h : A ∈ B) (x) (hx : x ∈ A) : x ∉ U :=
      (mem_sdiff.mp ((cov A h).2.1 hx)).2
    have notin : W ∉ B := fun h => out W h v hv (w hv)
    refine ⟨T,insert W B,m.trans sdiff_subset,bad,?_,?_,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl|j
      · exact ⟨⟨v,hv⟩,w.trans s,z⟩
      exact ⟨(cov A j).1,(cov A j).2.1.trans sdiff_subset,(cov A j).2.2⟩
    · intro A ha D hd x hx hy
      rcases mem_insert.mp ha with rfl|p <;> rcases mem_insert.mp hd with rfl|q
      · rfl
      · exact (out D q x hy (w hx)).elim
      · exact (out A p x hx (w hy)).elim
      exact sep A p D q x hx hy
    · rw [sum_insert notin,Nat.mul_add]
      have hh : M.card ≤ (M \ U).card + U.card := card_le_card_sdiff_add_card
      omega

lemma remove (P : Finset V → Prop)
    (bd : Bounded H t) (st : ∀ e ∈ H, start e ∈ e)
    (pb : 0 < b) (pc : 0 < C)
    (step : ∀ U, P U → U ⊆ S → CanPay H start b C S U) :
    ∃ T, T ⊆ S ∧ S.card ≤ T.card+4*C^2*b*t ∧ ∀ U, P U → ¬U ⊆ T := by
  obtain ⟨T,B,m,n,cov,sep,size⟩ := harvest P step S Subset.rfl
  have p := sample bd st pb pc sep (fun W hw => (cov W hw).2)
  exact ⟨T,m,size.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left C p).trans_eq (by ring)) _),n⟩

/-- Backward packing. Each round uses just one ambient set for its covers. -/
theorem pack (P : ℕ → Finset V → Prop)
    (bd : Bounded H t) (st : ∀ e ∈ H, start e ∈ e)
    (pb : 0 < b) (pc : 0 < C)
    (step : ∀ i, i < a → ∀ M, M ⊆ S → ∀ U, P i U → U ⊆ M →
      CanPay H start b C M U ∨ ∃ U', P (i+1) U' ∧ U' ⊆ M)
    (last : ∀ U, P a U → ¬ U ⊆ S) :
    ∃ T, T ⊆ S ∧ S.card ≤ T.card+a*(4*C^2*b*t) ∧ ∀ U, P 0 U → ¬U ⊆ T := by
  induction a generalizing P with
  | zero => exact ⟨S,Subset.rfl,by simp,last⟩
  | succ a ih =>
    obtain ⟨R,sub,sz,bad⟩ := ih (fun i => P (i+1))
      (fun i hi => step (i+1) (by omega)) last
    have cover : ∀ U, P 0 U → U ⊆ R → CanPay H start b C R U := by
      intro U hu s
      rcases step 0 (by omega) R sub U hu s with p|⟨U',h,h'⟩
      · exact p
      exact (bad U' h h').elim
    obtain ⟨T,w,e,n⟩ := remove _ bd st pb pc cover
    refine ⟨T,w.trans sub,?_,n⟩
    rw [Nat.succ_mul]
    omega

end LooseRamsey.Cyc
