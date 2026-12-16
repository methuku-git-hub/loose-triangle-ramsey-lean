module
public import LooseRamsey.Arrangement
@[expose] public section
set_option autoImplicit false
open Finset Real
namespace Higher
noncomputable section

/- Exponents of the two random counts on a block. They include the
retention probability once for an edge and three times for a triangle. -/
theorem block_powers (r d : ℤ) (hr : 3 ≤ r) (hd : d = 16*r) :
    2*d*r - d*(r-1) + (5-d*(r-1)) = 2*d+5 ∧
    2*d+4 + (d+4)*(2*(r-1)+(r-2)) + 3*(5-d*(r-1)) = d+12*r+3 ∧
    d+12*r+3 < 2*d+5 ∧ 2*d+4 < 2*d+5 ∧ 5-d*(r-1) < 0 := by
  subst d
  refine ⟨by ring, by ring, by omega, by omega, ?_⟩
  nlinarith

theorem scaling (D h γ r q K B n m : ℝ)
    (kp : K = γ*D*h) (bp : B = D*h^2)
    (np : n = B*q^3) (mp : m = 16*r*K*q^2) :
    n^2 * (16*r*γ)^3 * D = m^3*h := by
  rw [np,mp,kp,bp]
  ring

variable {L S : Type} [Fintype L] [Fintype S]
/-- A variance bound implies that at least half the lines meet the cutoff. -/
lemma many (q K r : ℝ) (k : L → ℝ) (hK : 0 < K) (hq : 0 < q)
    (hr : 1 ≤ r) (num : (Fintype.card L:ℝ) = q^3)
    (var : ∑ l, (k l - 16*r*K)^2 ≤ 2*q*K*(16*r*K*q^2)) :
    q^3/2 ≤ ∑ l, if 8*r*K ≤ k l then (1:ℝ) else 0 := by
  have rp : 0 < r := by linarith
  have H : 0 < 8*r*K := by positivity
  let u (l : L) := if 8*r*K ≤ k l then (1:ℝ) else 0
  have low : ∀ l, (8*r*K)^2 * (1 - u l) ≤ (k l - 16*r*K)^2 := by
    intro l
    unfold u
    split
    · simpa using sq_nonneg (k l - 16*r*K)
    · rename_i hh
      have a : 8*r*K ≤ -(k l - 16*r*K) := by linarith
      simpa only [sub_zero,mul_one,neg_sq] using
        pow_le_pow_left₀ H.le a 2
  have t := (sum_le_sum (s := univ) fun l _ => low l).trans var
  rw [←mul_sum, sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,num,mul_one] at t
  have extra : 0 ≤ 32*q^3*K^2*r*(r-1) := by
    have : 0 ≤ r-1 := by linarith
    positivity
  apply le_of_mul_le_mul_left _ (pow_pos H 2)
  change (8*r*K)^2 * (q^3/2) ≤ (8*r*K)^2 * ∑ l, u l
  linarith only [extra,t]

/-- The miss bound for one candidate set from the line estimates. -/
lemma one_set (q K r D h δ : ℝ) (k p : L → ℝ)
    (hK : 0 < K) (hq : 0 < q) (hr : 1 ≤ r) (hD : 0 < D) (hh : 0 < h) (hd : 0 < δ)
    (num : (Fintype.card L:ℝ) = q^3)
    (var : ∑ l, (k l - 16*r*K)^2 ≤ 2*q*K*(16*r*K*q^2))
    (nn : ∀ l, 0 ≤ p l) (unit : ∀ l, p l ≤ 1)
    (est : ∀ l, 8*r*K ≤ k l → p l ≤ 1 - δ*(4*r*K*(D^2*h))/(q*(D*h^2))) :
    ∏ l, p l ≤ exp (-(δ*(16*r*K*q^2)/8 * (D/h))) := by
  let u (l : L) := if 8*r*K ≤ k l then (1:ℝ) else 0
  let b := δ*(4*r*K*(D^2*h))/(q*(D*h^2))
  have rp : 0 < r := by linarith
  have pb : 0 < b := by unfold b; positivity
  have each (l : L) : p l ≤ exp (-(b*u l)) := by
    unfold u
    split
    · rename_i ag
      apply (est l ag).trans
      rw [mul_one]
      change 1-b ≤ exp (-b)
      linarith [add_one_le_exp (-b)]
    · simpa using unit l
  calc
    _ ≤ ∏ l, exp (-(b*u l)) := prod_le_prod₀ (fun l _ => nn l) (fun l _ => each l)
    _ = exp (-(b*∑ l, u l)) := by rw [←exp_sum, sum_neg_distrib, ←mul_sum]
    _ ≤ exp (-(b*(q^3/2))) := exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (many q K r k hK hq hr num var) pb.le))
    _ = _ := by congr 1; unfold b; field_simp; ring

variable [DecidableEq L]
variable {Ω : L → Type} [∀ l, Fintype (Ω l)]

/-- For each line l the choices are Ω l with weights w l. For s a
candidate vertex set, hit s l a means that choice a supplies an edge
of s. Choices on different lines need not have disjoint vertex sets.
The conclusion is a single simultaneous choice hitting every s. -/
theorem simultaneous (w : ∀ l, Ω l → ℝ) (hit : S → ∀ l, Ω l → Prop)
    [∀ s l a, Decidable (hit s l a)]
    (wn : ∀ l a, 0 ≤ w l a) (wt : ∀ l, ∑ a, w l a = 1)
    (moment : ∑ s, ∏ l, ∑ a, (if hit s l a then 0 else w l a) < 1) :
    ∃ f : ∀ l, Ω l, ∀ s, ∃ l, hit s l (f l) := by
  classical
  by_contra! bad
  let miss (s : S) (l : L) (a : Ω l) := if hit s l a then 0 else w l a
  have nn : ∀ s l a, 0 ≤ miss s l a := by
    intro s l a
    unfold miss
    split <;> simp [wn]
  have h : 1 ≤ ∑ s, ∏ l, ∑ a, miss s l a := by
    calc
      (1:ℝ) = ∏ l, ∑ a, w l a := by simp [wt]
      _ = ∑ f : ∀ l, Ω l, ∏ l, w l (f l) := Fintype.prod_sum w
      _ ≤ ∑ f : ∀ l, Ω l, ∑ s, ∏ l, miss s l (f l) := by
        apply sum_le_sum
        intro f _
        obtain ⟨s,hs⟩ := bad f
        have h1 := single_le_sum (s := univ) (f := fun r => ∏ l, miss r l (f l))
          (fun r _ => prod_nonneg fun l _ => nn _ _ _) (mem_univ s)
        simpa only [miss,ite_eq_right (hs _)] using h1
      _ = ∑ s, ∏ l, ∑ a, miss s l a := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => (Fintype.prod_sum (miss s)).symm
  exact moment.not_ge h

/-- Conditional global construction. S indexes internally independent m-sets.
The inputs include the line variance bound and the one-line estimate. -/
theorem global_choice (q K r D h δ t : ℝ) (m : ℕ)
    (k : S → L → ℝ) (w : ∀ l, Ω l → ℝ) (hit : S → ∀ l, Ω l → Prop)
    [∀ s l a, Decidable (hit s l a)]
    (wn : ∀ l a, 0 ≤ w l a) (wt : ∀ l, ∑ a, w l a = 1)
    (hK : 0 < K) (hq : 0 < q) (hr : 1 ≤ r) (hD : 0 < D) (hh : 0 < h) (hd : 0 < δ)
    (ht : 1 < t) (hm : (m:ℝ) = 16*r*K*q^2)
    (scale : 64/δ * log t ≤ D/h)
    (num : (Fintype.card L:ℝ) = q^3) (count : (Fintype.card S:ℝ) ≤ (t^2)^m)
    (var : ∀ s, ∑ l, (k s l - 16*r*K)^2 ≤ 2*q*K*(16*r*K*q^2))
    (est : ∀ s l, 8*r*K ≤ k s l →
       ∑ a, (if hit s l a then 0 else w l a) ≤ 1 - δ*(4*r*K*(D^2*h))/(q*(D*h^2))) :
    ∃ f : ∀ l, Ω l, ∀ s, ∃ l, hit s l (f l) := by
  apply simultaneous w hit wn wt
  let p s l := ∑ a, if hit s l a then 0 else w l a
  have rp : 0 < r := by linarith
  have mp : 0 < (m:ℝ) := by rw [hm]; positivity
  have single (s : S) : ∏ l, p s l ≤ exp (-(8*m*log t)) := by
    have nn (l : L) : 0 ≤ p s l := by
      apply sum_nonneg
      intro a _
      split <;> simp [wn]
    have unit (l : L) : p s l ≤ 1 := by
      apply le_trans _ (wt l).le
      apply sum_le_sum
      intro a _
      split <;> simp [wn]
    apply (one_set q K r D h δ (k s) (p s) hK hq hr hD hh hd num (var s) nn unit (est s)).trans
    apply exp_le_exp.mpr
    rw [←hm]
    apply neg_le_neg
    calc
      _ = δ * m / 8 * (64/δ * log t) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)
  calc
    _ ≤ ∑ _s : S, exp (-(8*m*log t)) := sum_le_sum (fun s _ => single s)
    _ = Fintype.card S * exp (-(8*m*log t)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (t^2)^m * exp (-(8*m*log t)) := mul_le_mul_of_nonneg_right count (exp_pos _).le
    _ = exp (m*log (t^2) + -(8*m*log t)) := by
      rw [exp_add,exp_nat_mul,exp_log (by positivity : 0 < t^2)]
    _ < 1 := by
      apply exp_lt_one_iff.mpr
      rw [log_pow]
      push_cast
      linarith only [mul_pos mp (log_pos ht)]

end
end Higher
