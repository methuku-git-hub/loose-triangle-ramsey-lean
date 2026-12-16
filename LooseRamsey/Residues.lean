module

public import LooseRamsey.Blocks

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

/- The four prime partitions and the coordinate box. In this version
we restrict the heights to 0,...,s^4-1. -/
abbrev U (s d : ℕ) := Fin d → Fin (s^2)
abbrev W (s d : ℕ) := U s d × Fin (s^4)
abbrev Key (s d : ℕ) := Fin d → Fin (16*s)
abbrev dim (r : ℕ) := 12*r+23
abbrev rate (s r : ℕ) := s^10 * (s^6)^r
abbrev pop (s d : ℕ) := (s^d)^2
abbrev cost (r : ℕ) := r^4+10
variable {s d r : ℕ}

def X (u : U s d) : Vec d := fun j => (u j).val
def Y (w : W s d) : ℤ := w.2.val

lemma cardU : Fintype.card (U s d) = pop s d := by
  simp [U,pop,←pow_mul,mul_comm]
lemma cardW : Fintype.card (W s d) = pop s d * s^4 := by
  rw [Fintype.card_prod,cardU,Fintype.card_fin]

structure Moduli (s : ℕ) where
  p : Fin 4 → ℕ
  pr : ∀ i, Nat.Prime (p i)
  lo : ∀ i, s < p i
  hi : ∀ i, p i ≤ 16*s
  apart : Function.Injective p

theorem moduli (sp : 0 < s) : Nonempty (Moduli s) := by
  have choices (i : Fin 4) := Nat.exists_prime_lt_and_le_two_mul (2^i.val*s) (by positivity)
  choose p a b c using choices
  have inc (i j : Fin 4) (h : i < j) : p i < p j := by
    apply lt_of_le_of_lt (c i) (lt_of_le_of_lt _ (b j))
    rw [←mul_assoc,←pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show i.val+1 ≤ j.val from h))
  refine ⟨p,a,?_,?_,?_⟩
  · intro i
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) (b i)
  · intro i
    apply (c i).trans
    rw [←mul_assoc,←pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (j:=4) (by decide) (by omega))
  · intro i j h
    exact le_antisymm (le_of_not_gt (fun t => (inc j i t).ne h.symm))
      (le_of_not_gt (fun t => (inc i j t).ne h))

namespace Moduli
variable (P : Moduli s)
def key (i : Fin 4) (u : U s d) : Key s d :=
  fun j => ⟨(u j).val % P.p i, (Nat.mod_lt _ (P.pr i).pos).trans_le (P.hi i)⟩
def col (i : Fin 4) (w : W s d) : ℕ := w.2.val % P.p i

theorem crt {a b : Fin (s^4)} (h : ∀ i, a.val ≡ b.val [MOD P.p i]) : a=b := by
  have cp (i j) (h : i ≠ j) := (Nat.coprime_primes (P.pr i) (P.pr j)).mpr (P.apart.ne h)
  have h1 := (Nat.modEq_and_modEq_iff_modEq_mul (cp 0 1 (by decide))).mp ⟨h 0,h 1⟩
  have h2 := (Nat.modEq_and_modEq_iff_modEq_mul
    ((cp 0 2 (by decide)).mul_left (cp 1 2 (by decide)))).mp ⟨h1,h 2⟩
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul
    (((cp 0 3 (by decide)).mul_left (cp 1 3 (by decide))).mul_left (cp 2 3 (by decide)))).mp
    ⟨h2,h 3⟩
  have g : s^4 ≤ P.p 0 * P.p 1 * P.p 2 * P.p 3 := by
    rw [show s^4=s*s*s*s by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (P.lo 0).le (P.lo 1).le)
      (P.lo 2).le) (P.lo 3).le
  exact Fin.ext (h3.eq_of_lt_of_lt (a.isLt.trans_le g) (b.isLt.trans_le g))

theorem cover (T : Fin 4 → Key s d → Finset ℕ) (ht : ∀ i z, (T i z).card ≤ r) :
    (univ.filter fun w : W s d => ∀ i, P.col i w ∈ T i (P.key i w.1)).card ≤
      r^4 * pop s d := by
  rw [←cardU,←card_univ]
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _)
  intro u _
  let B := Fintype.piFinset (fun i => T i (P.key i u))
  have bb : B.card ≤ r^4 := by
    unfold B
    rw [Fintype.card_piFinset]
    exact (prod_le_prod (fun i _ => ht i (P.key i u))).trans (by simp)
  apply le_trans _ bb
  apply card_le_card_of_injOn (fun w i => P.col i w)
  · intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    exact Fintype.mem_piFinset.mpr (fun i => by rw [←e]; exact (mem_filter.mp m).2 i)
  · intro v hv w hw e
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
      (P.crt (fun i => congrFun e i))

theorem sizes (i : Fin 4) (z : Key s d) :
    (univ.filter fun w : W s d => P.key i w.1 = z).card ≤ s^d * s^4 := by
  let f (w : W s d) : (Fin d → Fin s) × Fin (s^4) :=
    (fun j => ⟨(w.1 j).val / P.p i,(Nat.div_lt_iff_lt_mul (P.pr i).pos).mpr
      ((w.1 j).isLt.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ (P.lo i).le))⟩,w.2)
  have n : (univ : Finset ((Fin d → Fin s) × Fin (s^4))).card = s^d * s^4 := by
    simp
  apply le_trans _ n.le
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro v hv w hw h
  have he := congrArg Prod.snd h
  refine Prod.ext ?_ he
  funext j
  apply Fin.ext
  have m : (v.1 j).val % P.p i = (w.1 j).val % P.p i :=
    congrArg Fin.val (congrFun ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) j)
  have k : (v.1 j).val / P.p i = (w.1 j).val / P.p i :=
    congrArg Fin.val (congrFun (congrArg Prod.fst h) j)
  exact (Nat.mod_add_div _ (P.p i)).symm.trans (by rw [m,k,Nat.mod_add_div])
end Moduli


structure Core (s d r : ℕ) where
  H : Finset (Finset (W s d))
  size : ∀ e ∈ H, e.card = r
  sep : ∀ e ∈ H, ∃ p : ℤ, Prime p ∧ r < p.natAbs ∧
    ∀ v ∈ e, ∀ w ∈ e, v ≠ w →
     (∀ j, p ∣ X v.1 j - X w.1 j) ∧ ¬p ∣ Y v - Y w
  free : ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ¬ Loose (e : Set (W s d)) f g
  ind : ∀ S : Finset (W s d), (∀ e ∈ H, ¬ e ⊆ S) → S.card < cost r * pop s d

lemma slack (rs : r < s) (sp : 4 ≤ s) :
    2*s^4*(s^6)^r*r^2+r < rate s r := by
  have p : 0 < s := by omega
  have o : 0 < (s^6)^r := by positivity
  have m : s^6 * (s^6)^r < s^10 * (s^6)^r := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by decide)) o
  have u : 4*s^6 ≤ s^10 := by
    calc
      _ ≤ s^4*s^6 := Nat.mul_le_mul_right _ (sp.trans (Nat.le_self_pow (by decide) s))
      _ = _ := by ring
  have b := Nat.mul_le_mul_right ((s^6)^r) u
  have low : r < s^6 * (s^6)^r :=
    (rs.trans_le (Nat.le_self_pow (by decide) s)).trans_le (Nat.le_mul_of_pos_right _ o)
  have hi : 2*s^4*(s^6)^r*r^2 ≤ 2*(s^6*(s^6)^r) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rs.le 2))
    exact le_of_eq (by ring)
  unfold rate
  rw [mul_assoc] at b
  omega

theorem internal (r3 : 3 ≤ r) (rs : r < s) (dd : d = dim r) (big : 16^d ≤ s) :
    Nonempty (Core s d r) := by
  have sp : 4 ≤ s := by omega
  have ps : 0 < s := by omega
  obtain ⟨P⟩ := moduli ps
  let A := rate s r ^ 2 * s
  have eq : s^d = A*s^2 := by
    unfold A rate
    rw [dd]
    unfold dim
    rw [←pow_mul,←pow_add,←pow_mul,←pow_succ,←pow_add]
    congr 1
    omega
  let G : Block.Groups (W s d) (Key s d) :=
    { r := r, D := pop s d, A := A, L := s^6, R := rate s r
      k := fun i w => P.key i w.1, c := P.col, r3 := r3
      dp := by unfold pop; positivity
      ap := by unfold A rate; positivity
      lp := by positivity
      small := by unfold A; rw [mul_comm]; exact Nat.mul_le_mul_left _ rs.le
      first := by
        rw [cardW,mul_comm (pop s d),←mul_assoc]
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (sp.trans (Nat.le_self_pow (n:=2) (by decide) s))).trans
          (le_of_eq (by ring))
      few := by
        simp only [Key,Fintype.card_fun,Fintype.card_fin,pop,mul_pow]
        have le : 16^d ≤ s^2 := big.trans (Nat.le_self_pow (by decide) s)
        calc
          _ ≤ s^2 * s^d * A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
          _ = _ := by rw [eq]; ring
      sizes := by
        intro i z
        exact (P.sizes i z).trans (le_of_eq (by rw [eq]; ring))
      cover := P.cover }
  have cap : (2 * Fintype.card (W s d) * G.L^G.r)*G.r^2 + G.D*G.r < G.D*G.R := by
    change 2*Fintype.card (W s d)*(s^6)^r*r^2 + pop s d*r < pop s d*rate s r
    rw [cardW]
    convert Nat.mul_lt_mul_of_pos_left (slack rs sp) (show 0 < pop s d by unfold pop; positivity)
      using 1
    ring
  obtain ⟨H,he,free,ind⟩ := G.build cap (by rw [cardW]; unfold pop; positivity)
  refine ⟨H,fun e h => (he e h).1,?_,free,ind⟩
  intro e h
  obtain ⟨_,i,z,hm,hc⟩ := he e h
  refine ⟨(P.p i:ℤ),Nat.prime_iff_prime_int.mp (P.pr i),by simpa using rs.trans (P.lo i),?_⟩
  intro v hv w hw ne
  constructor
  · intro j
    have a : P.key i w.1 = P.key i v.1 := (hm w hw).trans (hm v hv).symm
    have b : (w.1 j).val ≡ (v.1 j).val [MOD P.p i] := congrArg Fin.val (congrFun a j)
    exact Nat.modEq_iff_dvd.mp b
  · intro u
    have b : w.2.val ≡ v.2.val [MOD P.p i] := Nat.modEq_iff_dvd.mpr u
    exact ne (hc hv hw b.symm)
end Higher
