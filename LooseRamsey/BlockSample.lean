module
public import LooseRamsey.ColorDraw
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
open Draw
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each list entry names the vertices whose simultaneous selection
requires one deletion. Its cost omits the probability of picking W. -/
def cost (b : ℕ) (L : Family V) : ℝ := ∑ T ∈ L, ((b:ℝ)⁻¹)^T.card

def Protect (H : Family V) (start : Finset V → V) (S W : Finset V) (L : Family V) :=
  (∀ T ∈ L, T.Nonempty ∧ Disjoint T W) ∧
  (∀ e ∈ H, e ⊆ S → 1 < (e ∩ W).card → ∃ x ∈ e, {x} ∈ L) ∧
  ∀ e ∈ H, e ⊆ S → start e ∈ W → ∃ T ∈ L, T ⊆ e

def Ready (H : Family V) (start : Finset V → V) (S W : Finset V) (b C : ℕ) :=
  ∃ L, Protect H start S W L ∧ cost b L ≤ (C:ℝ)*W.card

variable {H : Family V} {start : Finset V → V} {S W : Finset V} {L B : Family V}
  {b C t : ℕ}

lemma tags (sep : ∀ W ∈ B, ∀ W' ∈ B, ∀ x ∈ W, x ∈ W' → W = W') :
    ∃ f : V → Finset V, ∀ W ∈ B, ∀ x ∈ W, f x = W := by
  classical
  refine ⟨fun x => if h : ∃ A ∈ B, x ∈ A then h.choose else ∅,?_⟩
  intro W hw x hx
  have e : ∃ A ∈ B, x ∈ A := ⟨W,hw,hx⟩
  dsimp
  rw [dite_eq_left e]
  exact sep _ e.choose_spec.1 W hw x e.choose_spec.2 hx

section
variable (f : V → Finset V) (q : ℕ) [NeZero q]
def select (B : Family V) (g : Finset V → Fin q) :=
  (B.filter fun W => g W = 0).biUnion id
def fired {q : ℕ} [NeZero q] (f : V → Finset V) (W T : Finset V) (g : Finset V → Fin q) : Prop :=
  Set.InjOn f T ∧ W ∉ T.image f ∧ Draw.event (insert W (T.image f)) (fun _ => 0) g

lemma selected (sep : ∀ W ∈ B, ∀ W' ∈ B, ∀ x ∈ W, x ∈ W' → W = W') :
    mean (fun g : Finset V → Fin q => ((select q B g).card:ℝ)) =
      (∑ W ∈ B, (W.card:ℝ)) * (q:ℝ)⁻¹ := by
  have one (g : Finset V → Fin q) :
      ((select q B g).card:ℝ) = ∑ W ∈ B, if g W = 0 then (W.card:ℝ) else 0 := by
    unfold select
    rw [←sum_filter,card_biUnion, Nat.cast_sum]
    · rfl
    intro W m Z n ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (sep W (mem_filter.mp m).1 Z (mem_filter.mp n).1 _ hx hy)
  simp_rw [one]
  rw [avg_sum,sum_mul]
  apply sum_congr rfl
  intro W _
  simpa [event] using draw ({W} : Family V) (fun _ => (0:Fin q)) (W.card:ℝ)

lemma fire_cost (W T : Finset V) :
    mean (fun g : Finset V → Fin q => if fired f W T g then (1:ℝ) else 0)
      ≤ ((q:ℝ)⁻¹)^(T.card+1) := by
  by_cases h : Set.InjOn f T ∧ W ∉ T.image f
  · simp only [fired,h.1,h.2,not_false_eq_true,true_and]
    rw [draw,card_insert_of_notMem h.2,card_image_of_injOn h.1,Fintype.card_fin,one_mul]
  · have off (g : Finset V → Fin q) : ¬fired f W T g := fun a => h ⟨a.1,a.2.1⟩
    simp only [off,ite_false,avg_const]
    positivity

lemma bill {q : ℕ} [NeZero q] (pb : 0 < b) (pc : 0 < C) (eq : q = 2*C*b)
    (ok : Protect H start S W L) (cheap : cost b L ≤ (C:ℝ)*W.card) :
    (∑ T ∈ L, mean (fun g : Finset V → Fin q => if fired f W T g then (1:ℝ) else 0))
    ≤ W.card * (q:ℝ)⁻¹ / 2 := by
  have qp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have bp : (0:ℝ) < b := by exact_mod_cast pb
  have cp : (0:ℝ) < C := by exact_mod_cast pc
  have qe : (q:ℝ) = 2*C*b := by exact_mod_cast eq
  have le : b ≤ q := by rw [eq];exact Nat.le_mul_of_pos_left _ (by positivity)
  apply le_trans _ (show cost b L * ((q:ℝ)⁻¹/(2*C)) ≤ W.card * (q:ℝ)⁻¹ / 2 from
    (mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ (q:ℝ)⁻¹/(2*C))).trans_eq
      (by field_simp))
  unfold cost
  rw [sum_mul]
  apply sum_le_sum
  intro T ht
  apply le_trans (fire_cost f q W T)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr (ok.1 _ ht).1).ne'
  rw [hn,pow_succ,pow_succ,pow_succ]
  have inv : (q:ℝ)⁻¹ ≤ (b:ℝ)⁻¹ := inv_anti₀ bp (by exact_mod_cast le)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) inv n) (by positivity)) (by positivity))
  rw [qe]
  field_simp
  exact le_rfl

end
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
open Draw
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H : Family V} {start : Finset V → V} {S : Finset V} {B : Family V}
  {b C t q : ℕ}

lemma after_deletion [NeZero q] (bd : Bounded H t) (st : ∀ e ∈ H, start e ∈ e)
    (L : Finset V → Family V) (ok : ∀ W ∈ B, W ⊆ S ∧ Protect H start S W (L W))
    (f : V → Finset V) (tag : ∀ W ∈ B, ∀ x ∈ W, f x = W) (g : Finset V → Fin q) :
    ((select q B g).card:ℝ) - (∑ W ∈ B, ∑ T ∈ L W, if fired f W T g then (1:ℝ) else 0) ≤ t := by
  let I := select q B g
  let F := fun W => (L W).filter (fun T => fired f W T g)
  let A := B.sigma F
  have wit (p : ↥A) : p.val.2.Nonempty :=
    ((ok _ (mem_sigma.mp p.property).1).2.1 _ (mem_filter.mp (mem_sigma.mp p.property).2).1).1
  let x := fun p => (wit p).choose
  let D := univ.image x
  have out (W) (hw : W ∈ B) (T) (ht : T ∈ L W) (u : fired f W T g) :
      ∃ z ∈ T, z ∈ D := by
    let p : A := ⟨⟨W,T⟩,mem_sigma.mpr ⟨hw,mem_filter.mpr ⟨ht,u⟩⟩⟩
    exact ⟨x p,(wit p).choose_spec,mem_image_of_mem _ (mem_univ p)⟩
  have ind : Indept H (I \ D) := by
    intro e he sub
    have each (v) (hv : v ∈ e) : f v ∈ B ∧ g (f v) = 0 ∧ v ∈ f v := by
      obtain ⟨W,hw,m⟩ := mem_biUnion.mp (mem_sdiff.mp (sub hv)).1
      obtain ⟨w,o⟩ := mem_filter.mp hw
      rw [tag W w v m]
      exact ⟨w,o,m⟩
    have es : e ⊆ S := fun v h => (ok _ (each _ h).1).1 (each _ h).2.2
    have no (W) (hw : W ∈ B) (z : g W = 0) (T) (ht : T ∈ L W) (te : T ⊆ e)
        (inj : Set.InjOn f T) : False := by
      have miss : W ∉ T.image f := by
        intro h
        obtain ⟨v,m,eq⟩ := mem_image.mp h
        have k := (each _ (te m)).2.2
        rw [eq] at k
        exact disjoint_left.mp (((ok _ hw).2.1 T ht).2) m k
      have event : Draw.event (insert W (T.image f)) (fun _ => 0) g := by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact z
        obtain ⟨v,m,rfl⟩ := mem_image.mp ha
        exact (each v (te m)).2.1
      obtain ⟨u,m,n⟩ := out W hw T ht ⟨inj,miss,event⟩
      exact (mem_sdiff.mp (sub (te m))).2 n
    have inj : Set.InjOn f e := by
      intro v hv w hw eq
      by_contra ne
      obtain ⟨m,z,a⟩ := each _ hv
      have n := (each _ hw).2.2
      rw [←eq] at n
      obtain ⟨y,yh,yt⟩ := (ok _ m).2.2.1 _ he es
        (one_lt_card.mpr ⟨v,mem_inter.mpr ⟨hv,a⟩,w,mem_inter.mpr ⟨hw,n⟩,ne⟩)
      exact no _ m z _ yt (singleton_subset_iff.mpr yh) (by
        intro p hp q hq _
        simp only [Finset.mem_coe,mem_singleton] at hp hq
        exact hp.trans hq.symm)
    obtain ⟨m,z,a⟩ := each _ (st e he)
    obtain ⟨T,ht,sube⟩ := (ok _ m).2.2.2 e he es a
    exact no _ m z _ ht sube (fun _ u _ v => inj (sube u) (sube v))
  have b := bd _ ind
  have dz : D.card ≤ A.card := card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  have small : I.card ≤ (I \ D).card + D.card := card_le_card_sdiff_add_card
  have bound : I.card ≤ t + A.card := by omega
  rw [sub_le_iff_le_add]
  have m : (∑ W ∈ B, ∑ T ∈ L W, if fired f W T g then (1:ℝ) else 0) = (A.card:ℝ) := by
    unfold A F
    simp only [card_sigma,Nat.cast_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [m]
  exact_mod_cast bound

theorem sample (bd : Bounded H t) (st : ∀ e ∈ H, start e ∈ e)
    (pb : 0 < b) (pc : 0 < C)
    (sep : ∀ W ∈ B, ∀ W' ∈ B, ∀ x ∈ W, x ∈ W' → W = W')
    (blocks : ∀ W ∈ B, W ⊆ S ∧ Ready H start S W b C) :
    ∑ W ∈ B, W.card ≤ 4*C*b*t := by
  let q := 2*C*b
  have pq : 0 < q := by unfold q;positivity
  let _ : NeZero q := ⟨pq.ne'⟩
  obtain ⟨f,tag⟩ := tags sep
  choose! L hl using fun W hw => (blocks W hw).2
  have prot := fun W hw => And.intro (blocks W hw).1 (hl W hw).1
  have m := avg_le (fun g : Finset V → Fin q => after_deletion bd st L prot f tag g)
  rw [avg_sub,selected q sep,avg_sum] at m
  have c := sum_le_sum (s:=B) (fun W hw =>
    bill f (q:=q) pb pc rfl (hl W hw).1 (hl W hw).2)
  simp_rw [avg_sum] at m
  simp_rw [div_eq_mul_inv] at c
  rw [←sum_mul,←sum_mul,←div_eq_mul_inv] at c
  have result : (∑ W ∈ B, (W.card:ℝ)) * (q:ℝ)⁻¹ ≤ 2*t := by linarith only [m,c]
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)] at result
  have bnd : ∑ W ∈ B, W.card ≤ 2*t*q := by exact_mod_cast result
  apply bnd.trans_eq
  unfold q
  ring
end LooseRamsey.Cyc
