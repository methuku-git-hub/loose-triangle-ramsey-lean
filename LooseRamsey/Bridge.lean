module

public import LooseRamsey.Lower
public import LooseRamsey.Structure

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Family V}
/-- The stronger three-witness exclusion used in Section 5 of the paper. -/
def Strong (G : Family V) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, ∀ g ∈ G, ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
    x ∈ e → y ∈ e → y ∈ f → z ∈ f → z ∈ g → x ∈ g →
    ∃ w ∈ ({x,y,z} : Finset V), w ∈ e ∧ w ∈ f ∧ w ∈ g

lemma free_of_strong (s : Strong G) : Free G := by
  rintro e he f hf g hg ⟨a,b,c,d⟩
  obtain ⟨y,ey⟩ := card_eq_one.mp a
  obtain ⟨x,ex⟩ := card_eq_one.mp b
  obtain ⟨z,ez⟩ := card_eq_one.mp c
  have no (w : V) (e1 : w ∈ e) (f1 : w ∈ f) (g1 : w ∈ g) : False := by
    have m : w ∈ e ∩ f ∩ g := mem_inter.mpr ⟨mem_inter.mpr ⟨e1,f1⟩,g1⟩
    rw [d] at m
    exact notMem_empty _ m
  obtain ⟨ye,yf⟩ := mem_inter.mp (show y ∈ e ∩ f by rw [ey]; simp)
  obtain ⟨xe,xg⟩ := mem_inter.mp (show x ∈ e ∩ g by rw [ex]; simp)
  obtain ⟨zf,zg⟩ := mem_inter.mp (show z ∈ f ∩ g by rw [ez]; simp)
  have xy : x ≠ y := fun eq => no y ye yf (eq ▸ xg)
  have yz : y ≠ z := fun eq => no z (eq ▸ ye) zf zg
  have zx : z ≠ x := fun eq => no x xe (eq ▸ zf) xg
  obtain ⟨w,_,u,v,j⟩ := s e he f hf g hg x y z xy yz zx xe ye yf zf zg xg
  exact no w u v j

lemma realize {m : ℕ} (ex : Fibers.Example V m) :
    ∃ G : Family V, (∀ e ∈ G, e.card = 3) ∧ Free G ∧ Strong G ∧
      ∀ S : Finset V, S.card = m → ¬Indept G S := by
  obtain ⟨E,size,fr,hit⟩ := ex
  let B : Family V := univ.filter (fun e => E (↑e))
  have mem (e : Finset V) : e ∈ B ↔ E (↑e) := by simp [B]
  have strong : Strong B := by
    intro e he f hf g hg x y z xy yz zx xe ye yf zf zg xg
    obtain ⟨w,hw,ew,fw,gw⟩ := fr _ _ _ ((mem e).mp he) ((mem f).mp hf) ((mem g).mp hg)
      x y z xy yz zx xe ye yf zf zg xg
    exact ⟨w,by simpa using hw,ew,fw,gw⟩
  refine ⟨B,?_,free_of_strong strong,strong,?_⟩
  · intro e he
    obtain ⟨x,y,z,a,b,c,eq⟩ := size _ ((mem e).mp he)
    exact card_eq_three.mpr ⟨x,y,z,a,c.symm,b,Finset.coe_injective (by simpa using eq)⟩
  · intro S sm hs
    obtain ⟨e,he,se⟩ := hit S sm
    have ee : (↑e.toFinset : Set V) = e := Set.coe_toFinset e
    apply hs e.toFinset ((mem _).mpr (ee.symm ▸ he))
    exact fun x hx => se (Set.mem_toFinset.mp hx)
end LooseRamsey
end
