module
public import LooseRamsey.Compare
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

def Blocked (J : Family V) (W Z : Finset V) : Prop :=
  Disjoint W Z ∧ ∀ e ∈ J, Disjoint e Z → (e ∩ W).card ≤ 1

lemma total {A B : Type} [DecidableEq B] (s : Finset A) (f : A → Finset B)
    {n : ℕ} (b : ∀ i ∈ s, (f i).card ≤ n) : (s.biUnion f).card ≤ s.card*n :=
  card_biUnion_le.trans ((sum_le_sum b).trans (by simp))

lemma extremes (U : Finset V) (p : 1 < (e ∩ U).card) :
    ∃ x ∈ e ∩ U, ∃ y ∈ e ∩ U, x ≠ y ∧
      ∀ v ∈ e, v ∈ U → idx x ≤ idx v ∧ idx v ≤ idx y := by
  have ne := card_pos.mp (by omega : 0 < (e ∩ U).card)
  obtain ⟨x,hx,a⟩ := exists_min_image _ idx ne
  obtain ⟨y,hy,b⟩ := exists_max_image _ idx ne
  refine ⟨x,hx,y,hy,?_,fun v m h => ⟨a v (mem_inter.mpr ⟨m,h⟩),b v (mem_inter.mpr ⟨m,h⟩)⟩⟩
  rintro rfl
  obtain ⟨v,hv,w,hw,n⟩ := one_lt_card.mp p
  exact n (sameIdx (le_antisymm ((b _ hv).trans (a _ hw)) ((b _ hw).trans (a _ hv))))

theorem comparison {I : Type} [Fintype I] (sz : ∀ e ∈ J, e.card ≤ r)
    {D : Finset V} (ne : U.Nonempty) (du : Disjoint D U)
    (h : Finset I → ℕ) (hr : ∀ A, 0 < h A ∧ h A ≤ l)
    (w : V → I → ℕ)
    (limit : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Ban J D x y (h (ties w x y))) :
    ∃ W Z, W ⊆ U ∧ W.Nonempty ∧ Blocked J W Z ∧
      U.card ≤ (l+1)^(3^Fintype.card I)*W.card ∧
      Z.card ≤ D.card + U.card + U.card*(3^Fintype.card I*(l*r)) := by
  choose col B prop using longest sz h hr w U D
  obtain ⟨W,sub,wn,size,const⟩ := popular U ne col
  simp only [Fintype.card_fun,Fintype.card_fin] at size
  let A := U.biUnion fun x => univ.biUnion (B x)
  let Z := D ∪ (U \ W) ∪ (A \ U)
  have inside (e : Finset V) (dis : Disjoint e Z) (x) (hx : x ∈ e ∩ U) : x ∈ W := by
    by_contra n
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact disjoint_left.mp dis a (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨b,n⟩)))
  refine ⟨W,Z,sub,wn,⟨?_,?_⟩,size,?_⟩
  · apply disjoint_left.mpr
    intro v hv hz
    rcases mem_union.mp hz with m|m
    · rcases mem_union.mp m with n|n
      · exact disjoint_left.mp du n (sub hv)
      exact (mem_sdiff.mp n).2 hv
    exact (mem_sdiff.mp m).2 (sub hv)
  · intro e he dis
    by_contra! p
    obtain ⟨x,hx,y,hy,xy,ext⟩ := extremes U
      (p.trans_le (card_le_card (inter_subset_inter Subset.rfl sub)))
    let P := pattern w x y
    obtain ⟨a,b,_⟩ := prop x P
    have ed : Disjoint e D := (disjoint_union_right.mp (disjoint_union_right.mp dis).1).1
    have off : Disjoint e (B x P \ U) := by
      refine disjoint_left.mpr (fun v hv m => disjoint_left.mp dis hv (mem_union_right _ ?_))
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,
        mem_biUnion.mpr ⟨P,mem_univ _,(mem_sdiff.mp m).1⟩⟩,(mem_sdiff.mp m).2⟩
    have path := appendEnd a (mem_inter.mp hx).2 he (mem_inter.mp hx).1 (mem_inter.mp hy).1
      xy ed ext rfl off
    have c := congrFun (const x (inside e dis x hx) y (inside e dis y hy)) P
    have k : (col x P).val+1 < len h P := by
      by_contra! m
      rcases path.2.2 with ⟨z,_⟩|⟨v,hv,p,q⟩
      · omega
      have eq : h (ties w v y) = (col x P).val+1 :=
        (patternLen h (show pattern w v y = P from p)).trans (by omega)
      apply limit v hv y (mem_inter.mp hy).2 q.ne _ _ path.1
      rwa [eq]
    have u := (prop y P).2.2.2 _ _ path k
    rw [←c] at u
    omega
  have cost : A.card ≤ U.card*(3^Fintype.card I*(l*r)) := by
    refine total _ _ (fun x _ => ?_)
    simpa using total univ (B x) (fun i _ => (prop x i).2.2.1)
  unfold Z
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_le_card sdiff_subset) _)) ((card_le_card sdiff_subset).trans cost)
end LooseRamsey.Cyc
