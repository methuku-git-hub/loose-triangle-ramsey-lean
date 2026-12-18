module

public import LooseRamsey.Colors
public import LooseRamsey.Centers

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

/-! # Reserving points for centers and completing their edges -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Directions Chance
variable {F : Type} [Field F] [Fintype F] {s d r n : ℕ}

lemma bound_pos (r3 : 3 ≤ r) (ps : 0 < s) : 0 < bound s d r := by
  have rp : 0 < r := by omega
  unfold bound mult cost pop;positivity

lemma reserve (r3 : 3 ≤ r) (ps : 0 < s) (T : Finset (Vert F s d))
    (small : ∀ z, (T.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4)
    (big : 8*r*bound s d r ≤ T.card) :
    ∃ P : Finset (Point F),
      (T.card:ℝ)/2 ≤ (T.filter fun x => x.1 ∈ P).card ∧
      (T.card:ℝ)/3 ≤ (T.filter fun x => x.1 ∉ P).card := by
  let K := (bound s d r:ℝ)
  have kp : 0 < K := Nat.cast_pos.mpr (bound_pos r3 ps)
  have many : 6*K ≤ (T.card:ℝ) := by
    have z : 6*bound s d r ≤ T.card :=
      (Nat.mul_le_mul_right _ (show 6 ≤ 8*r by omega)).trans big
    unfold K; exact_mod_cast z
  let f (z : Point F) := ((T.filter fun v => v.1 = z).card:ℝ)
  have h (z) : f z ≤ K := by
    apply Nat.cast_le.mpr
    apply (small _).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_left _ (show 0 < r by omega))))
  have tot (P : Finset (Point F)) : ∑ z ∈ P, f z = (T.filter fun x => x.1 ∈ P).card := by
    unfold f
    exact_mod_cast sum_card_fiberwise_eq_card_filter T P Prod.fst
  obtain ⟨P,_,lo,up⟩ := Fibers.cut univ f ((T.card:ℝ)/2) K (by linarith) h
    (by rw [tot];simp)
  rw [tot] at lo up
  have cnt : ((T.filter fun x => x.1 ∈ P).card:ℝ) +
      (T.filter fun x => x.1 ∉ P).card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T) (fun x => x.1 ∈ P)
  exact ⟨P,lo,by linarith⟩

variable [NeZero s] {e : F ↪ Ix s d × Fin n} {l : Line F}

def missed (e : F ↪ Ix s d × Fin n) (X : Finset (Vert F s d)) (g : DrawCenters s d n)
    (u : Palette F s d r) := ∀ x ∈ X, selected e g x → ¬ (u x.1).1 = none

lemma complete_edge (r3 : 3 ≤ r) (S : Finset (Vert F s d)) (P : Finset (Point F))
    (X Y : Finset (Vert F s d))
    (onX : ∀ x ∈ X, x ∈ S ∧ On l x.1 ∧ x.1 ∈ P)
    (onY : ∀ x ∈ Y, x ∈ S ∧ On l x.1 ∧ x.1 ∉ P)
    (small : ∀ z, (Y.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4)
    (g : DrawCenters s d n) (u : Palette F s d r) (found : ¬missed e X g u) :
    Pr (fun v => ¬Hit e S l (g,mix P u v)) ≤
      r * exp (-(Y.card/(bound s d r:ℝ))) := by
  unfold missed at found
  push Not at found
  obtain ⟨x,hx,cx,zx⟩ := found
  obtain ⟨xs,xl,xp⟩ := onX x hx
  let j := address e x
  let Bad (i : I r) (v : Palette F s d r) := ∀ y ∈ Y, ¬supplies (v y.1) j i y.2
  apply le_trans _ (show (∑ i, prob (uniform (Palette F s d r)) (Bad i)) ≤
      r * exp (-(Y.card/(bound s d r:ℝ))) from
    (sum_le_sum (fun i _ => miss_color r3 j i Y small)).trans (by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (exp_pos _).le))
  apply cover unn
  intro v hv
  by_contra! h
  apply hv
  refine ⟨x,xs,xl,⟨cx,?_⟩,?_⟩
  · change (mix P u v x.1).1 = none
    rw [mix,ite_eq_left xp,zx]
  intro i
  have k := h i (mem_univ i)
  unfold Bad at k
  push Not at k
  obtain ⟨y,hy,a⟩ := k
  obtain ⟨ys,yl,yp⟩ := onY y hy
  exact ⟨y,ys,yl,by change supplies (mix P u v y.1) _ _ _; rw [mix,ite_eq_right yp];exact a⟩

lemma first_part [NeZero n] (r3 : 3 ≤ r) (X : Finset (Vert F s d))
    (onX : ∀ x ∈ X, On l x.1) (e : F ↪ Ix s d × Fin n) :
    av (fun g : DrawCenters s d n => Pr (missed (r:=r) e X g)) ≤
      exp (-(1/(r:ℝ) * (X.card / (n*(Fintype.card (Fiber s d):ℝ))))) := by
  have k := center_miss X (address e) (seat e) Prod.fst
    (fun _ _ h => congrArg (fun p : Point F => (e p.1).1) h)
    (fun x hx y hy => seat_inj e (onX _ hx) (onX _ hy))
    (fun a : Paint s d r => a.1 = none)
  rw [dark_prob r3,show Fintype.card (Seat s d n) = n*Fintype.card (Fiber s d) by
    rw [Fintype.card_prod,Fintype.card_fin],Nat.cast_mul] at k
  exact k

end Higher
end

/-! # The exponential bound on a line -/

open Finset Real
open scoped Classical
noncomputable section
namespace Higher
open Directions Chance
variable {F : Type} [Field F] [Fintype F] {s d r n : ℕ}

lemma combine {μ c : ℝ} (pos : 0 ≤ μ) (small : c ≤ 1/2 * exp (-μ)) :
    c + (1-c) * exp (-μ) ≤ exp (-(μ/2)) := by
  have k : exp (-μ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have non := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr k)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-μ)) (exp_pos (-μ)).le
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (μ/2)) (exp_pos (-μ)).le
  rw [←exp_add,show -μ+μ/2=-(μ/2) by ring] at e
  linarith only [non,h,e]

lemma line_parameters {q J F K k r x y n : ℝ}
    (qp : 0 < q) (jp : 0 < J) (fp : 1 ≤ F) (kp : 0 < K) (r1 : 1 ≤ r) (np : 0 < n)
    (classSize : J*n ≤ 2*q) (wide : 2*(J*(8*r*K)+1) ≤ q)
    (big : 8*r*K ≤ k) (first : k/2 ≤ x) (last : k/3 ≤ y) :
    let μ := J*k/(4*r*q*F)
    0 ≤ μ ∧ μ ≤ 1/r * (x/(n*F)) ∧ r*exp (-(y/K)) ≤ 1/2*exp (-μ) := by
  let μ := J*k/(4*r*q*F)
  have rp : 0 < r := by linarith
  have f0 : 0 < F := by linarith
  have k0 := lt_of_lt_of_le (show 0 < 8*r*K by positivity) big
  have mid : μ ≤ k/(6*K) := by
    have u : 6*K*J ≤ 4*r*q*F := by
      have a : 6*K*J ≤ q := by
        linarith only [wide,mul_le_mul_of_nonneg_right r1 (show 0 ≤ K*J by positivity),
          show 0 ≤ K*J by positivity]
      exact a.trans ((le_mul_of_one_le_left qp.le (by linarith : 1 ≤ 4*r)).trans
        (le_mul_of_one_le_right (by positivity) fp))
    unfold μ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right u k0.le]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have t := mul_le_mul_of_nonneg_right classSize k0.le
    have a := mul_le_mul_of_nonneg_right first qp.le
    linarith only [mul_le_mul_of_nonneg_right t (mul_pos rp f0).le,
      mul_le_mul_of_nonneg_right a (mul_pos rp f0).le]
  · have yk : r ≤ y/K - μ := by
      have t : r ≤ k/(6*K) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_pos rp kp]
      have z : 2*(k/(6*K)) ≤ y/K := by field_simp; linarith
      linarith
    have h : 2*r ≤ exp (y/K - μ) := by
      have a := add_one_le_exp ((y/K-μ)/2)
      have b := pow_le_pow_left₀ (by linarith : 0 ≤ (y/K-μ)/2+1) a 2
      rw [sq (exp _),←exp_add,add_halves] at b
      nlinarith only [sq_nonneg ((y/K-μ)/2-1),b,yk]
    have m := mul_le_mul_of_nonneg_right h (exp_pos (-(y/K))).le
    rw [← exp_add,show y/K-μ + -(y/K) = -μ by ring] at m
    change _ ≤ 1/2 * exp (-μ)
    linarith only [m]

variable [NeZero s] [NeZero n]

/-- Claim 5.2. The embedding assigns the q abscissas to classes
with n slots each. Unused slots produce no center. -/
theorem line_test (e : F ↪ Ix s d × Fin n) (r3 : 3 ≤ r)
    (S : Finset (Vert F s d)) (l : Line F)
    (lim : ∀ z, (S.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4)
    (classSize : number s d*n ≤ 2*Fintype.card F)
    (wide : 2*(number s d*(8*r*bound s d r)+1) ≤ Fintype.card F)
    (big : 8*r*bound s d r ≤ (S.filter fun v => On l v.1).card) :
    Pr (fun w : Draw F s d r n => ¬Hit e S l w) ≤
      exp (-(number s d * ((S.filter fun v => On l v.1).card:ℝ) /
        (8*r*Fintype.card F*Fintype.card (Fiber s d)))) := by
  let T := S.filter fun v => On l v.1
  have sub (Z : Finset (Vert F s d)) (sz : Z ⊆ T) (z) :
      (Z.filter fun v => v.1 = z).card ≤ cost r * pop s d * s^4 :=
    (card_le_card (filter_subset_filter _ (sz.trans (filter_subset _ _)))).trans (lim _)
  have ps := NeZero.pos s
  obtain ⟨P,lo,hi⟩ := reserve r3 ps T (sub _ (Subset.refl _)) big
  let X := T.filter fun x => x.1 ∈ P
  let Y := T.filter fun x => x.1 ∉ P
  have hx (x) (h : x ∈ X) : x ∈ S ∧ On l x.1 ∧ x.1 ∈ P := by
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hp⟩
  have hy (x) (h : x ∈ Y) : x ∈ S ∧ On l x.1 ∧ x.1 ∉ P := by
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hp⟩
  let μ := number s d * (T.card:ℝ) / (4*r*Fintype.card F*Fintype.card (Fiber s d))
  let c := r * exp (-(Y.card/(bound s d r:ℝ)))
  have jp : 0 < number s d := by unfold number pop;positivity
  obtain ⟨non,low,miss⟩ := line_parameters (J:=(number s d:ℝ)) (q:=(Fintype.card F:ℝ))
    (F:=(Fintype.card (Fiber s d):ℝ)) (K:=(bound s d r:ℝ)) (r:=(r:ℝ)) (n:=(n:ℝ))
    (by positivity) (by positivity) (by exact_mod_cast (Fintype.card_pos (α:=Fiber s d)))
    (Nat.cast_pos.mpr (bound_pos r3 ps)) (by exact_mod_cast (by omega : 1 ≤ r))
    (Nat.cast_pos.mpr (NeZero.pos n)) (by exact_mod_cast classSize) (by exact_mod_cast wide)
    (by exact_mod_cast big) lo hi
  have c1 : c ≤ 1 := miss.trans ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/2)
    (exp_le_one_iff.mpr (neg_nonpos.mpr non))).trans (by norm_num))
  let f (g : DrawCenters s d n) := Pr (missed (r:=r) e X g)
  have h : av f ≤ exp (-μ) := (first_part (l:=l) r3 X (fun _ a => (hx _ a).2.1) e).trans
    (exp_le_exp.mpr (neg_le_neg low))
  rw [pr_pair]
  calc
    _ ≤ av (fun g => c + (1-c)*f g) := by
      apply av_mono
      intro g
      apply conditional P _ (missed e X g)
      exact fun u got => complete_edge r3 S P X Y hx hy (sub Y (filter_subset _ _)) g u got
    _ = c + (1-c)*av f := by rw [av_add,av_mul f (1-c),av_const]
    _ ≤ c + (1-c)*exp (-μ) := by gcongr
    _ ≤ exp (-(μ/2)) := combine non miss
    _ = _ := by unfold μ T;congr 2;ring

end Higher
end
