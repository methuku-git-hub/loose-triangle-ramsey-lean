module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Set.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# The matching lower bound in uniformity three
-/

/- The affine point construction and local center rule.
K can be any field. V can be any set of copies of points. I indexes
rows and columns. A type assignment may differ on different lines. -/
namespace Fibers
variable {K V I : Type} [Field K]

abbrev Point (K : Type) := K × K × K
abbrev Line (K : Type) := K × K × K

/-- A line with slope a and intercepts b,c consists of
(t, b + at, c + a^2 t) for t in K. -/
def On (l : Line K) (p : Point K) : Prop :=
  p.2.1 = l.2.1 + l.1*p.1 ∧ p.2.2 = l.2.2 + l.1^2*p.1

lemma fst_ne {l : Line K} {x y : Point K} (hx : On l x) (hy : On l y)
    (hne : x ≠ y) : x.1 ≠ y.1 := by
  intro h
  exact hne (Prod.ext h (Prod.ext (by rw [hx.1,hy.1,h]) (by rw [hx.2,hy.2,h])))

lemma same {l m : Line K} {x : Point K} (hl : On l x) (hm : On m x)
    (ha : l.1 = m.1) : l=m := by
  refine Prod.ext ha (Prod.ext ?_ ?_)
  · have h := hl.1.symm.trans hm.1
    rw [ha] at h
    exact add_right_cancel h
  · have h := hl.2.symm.trans hm.2
    rw [ha] at h
    exact add_right_cancel h

lemma directions {a b c u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h0 : u+v+w = 0) (h1 : a*u + b*v + c*w = 0)
    (h2 : a^2*u + b^2*v + c^2*w = 0) : a=b ∧ b=c := by
  have part : (a-b)*(a-c)*u = 0 := by
    calc
      _ = (a^2*u+b^2*v+c^2*w)-(b+c)*(a*u+b*v+c*w)+b*c*(u+v+w) := by ring
      _ = 0 := by rw [h0,h1,h2]; ring
  have eq := (mul_eq_zero.mp part).resolve_right hu
  rcases mul_eq_zero.mp eq with hab | hac
  · have ab := sub_eq_zero.mp hab
    have h : (c-b)*w = 0 := by
      calc
        _ = a*u+b*v+c*w-b*(u+v+w) := by rw [ab]; ring
        _ = 0 := by rw [h0,h1]; ring
    exact ⟨ab, (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw)).symm⟩
  · have ac := sub_eq_zero.mp hac
    have h : (b-a)*v = 0 := by
      calc
        _ = a*u+b*v+c*w-a*(u+v+w) := by rw [ac]; ring
        _ = 0 := by rw [h0,h1]; ring
    have ba := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv)
    exact ⟨ba.symm,ba.trans ac⟩

/-- A projected triangle on three distinct points lies on one base line.
The statement also handles the case of two coinciding lines. -/
theorem common_line {l m n : Line K} {x y z : Point K}
    (lx : On l x) (ly : On l y) (my : On m y)
    (mz : On m z) (nz : On n z) (nx : On n x)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : l=m ∧ m=n := by
  have h1 : l.1*(x.1-y.1)+m.1*(y.1-z.1)+n.1*(z.1-x.1) = 0 := by
    calc
      _ = ((l.2.1+l.1*x.1)-(l.2.1+l.1*y.1)) +
          ((m.2.1+m.1*y.1)-(m.2.1+m.1*z.1)) +
          ((n.2.1+n.1*z.1)-(n.2.1+n.1*x.1)) := by ring
      _ = 0 := by rw [← lx.1,← ly.1,← my.1,← mz.1,← nz.1,← nx.1]; ring
  have h2 : l.1^2*(x.1-y.1)+m.1^2*(y.1-z.1)+n.1^2*(z.1-x.1) = 0 := by
    calc
      _ = ((l.2.2+l.1^2*x.1)-(l.2.2+l.1^2*y.1)) +
          ((m.2.2+m.1^2*y.1)-(m.2.2+m.1^2*z.1)) +
          ((n.2.2+n.1^2*z.1)-(n.2.2+n.1^2*x.1)) := by ring
      _ = 0 := by rw [← lx.2,← ly.2,← my.2,← mz.2,← nz.2,← nx.2]; ring
  obtain ⟨lm,mn⟩ := directions (sub_ne_zero.mpr (fst_ne lx ly xy))
    (sub_ne_zero.mpr (fst_ne my mz yz)) (sub_ne_zero.mpr (fst_ne nz nx zx))
    (by ring) h1 h2
  exact ⟨same ly my lm,same mz nz mn⟩

/-- Each type specifies the cell or the color in the local partitions. -/
inductive Role (I : Type) where
  | center (i j : I)
  | left (i : I)
  | right (j : I)
open Role

structure Data (K V I : Type) where
  projection : V → Point K
  c : Line K → I → I → V
  role : Line K → V → Role I
  marked : ∀ l i j, role l (c l i j) = center i j

namespace Data
variable (D : Data K V I)

/-- The actual set of three vertices is transversal and lies on l. -/
def EdgeOn (l : Line K) (e : Set V) : Prop :=
  (∀ x ∈ e, On l (D.projection x)) ∧
  (∀ x ∈ e, ∀ y ∈ e, x ≠ y → D.projection x ≠ D.projection y) ∧
  ∃ i j u v, D.role l u = left i ∧ D.role l v = right j ∧ e = {D.c l i j, u, v}

def Edge (e : Set V) : Prop := ∃ l, D.EdgeOn l e

/-- A pair of vertices in a local edge has one of six ordered type pairs. -/
def Pair (i j : I) (x y : Role I) : Prop :=
  (x = center i j ∧ y = left i) ∨ (x = center i j ∧ y = right j) ∨
  (x = left i ∧ y = center i j) ∨ (x = right j ∧ y = center i j) ∨
  (x = left i ∧ y = right j) ∨ (x = right j ∧ y = left i)

lemma pair {l : Line K} {e : Set V} {x y : V} (he : D.EdgeOn l e)
    (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y) :
    ∃ i j, D.c l i j ∈ e ∧ Pair i j (D.role l x) (D.role l y) := by
  obtain ⟨i,j,u,v,hl,hr,eq⟩ := he.2.2
  subst e
  refine ⟨i,j,by simp,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | simp_all [Pair,D.marked]

omit [Field K] in
lemma indices {i j k h r s : I} {x y z : Role I}
    (h1 : Pair i j x y) (h2 : Pair k h y z) (h3 : Pair r s z x) :
    i=k ∧ j=h ∧ k=r ∧ h=s ∧ (x = center i j ∨ y = center i j ∨ z = center i j) := by
  unfold Pair at *
  grind

lemma center_vertex {l : Line K} {e : Set V} {x : V} {i j : I}
    (he : D.EdgeOn l e) (hx : x ∈ e) (hc : D.role l x = center i j) :
    x = D.c l i j := by
  obtain ⟨a,b,u,v,hl,hr,eq⟩ := he.2.2
  subst e
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp_all [D.marked]

/-- A stronger statement than needed. Any three edges realizing the
three pairs of three distinct vertices share one of those vertices. -/
theorem common_vertex {e f g : Set V} {x y z : V}
    (he : D.Edge e) (hf : D.Edge f) (hg : D.Edge g)
    (ex : x ∈ e) (ey : y ∈ e) (fy : y ∈ f) (fz : z ∈ f)
    (gz : z ∈ g) (gx : x ∈ g) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    ∃ w, w ∈ ({x,y,z} : Set V) ∧ w ∈ e ∧ w ∈ f ∧ w ∈ g := by
  obtain ⟨l,hl⟩ := he
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  obtain ⟨lm,mn⟩ := common_line (hl.1 x ex) (hl.1 y ey) (hm.1 y fy)
    (hm.1 z fz) (hn.1 z gz) (hn.1 x gx)
    (hl.2.1 x ex y ey xy) (hm.2.1 y fy z fz yz) (hn.2.1 z gz x gx zx)
  subst n
  subst m
  obtain ⟨i,j,hi,hij⟩ := D.pair hl ex ey xy
  obtain ⟨k,h,hk,hkh⟩ := D.pair hm fy fz yz
  obtain ⟨r,s,hr,hrs⟩ := D.pair hn gz gx zx
  obtain ⟨ik,jh,kr,hs,hw⟩ := indices hij hkh hrs
  subst k
  subst h
  subst r
  subst s
  refine ⟨D.c l i j,?_,hi,hk,hr⟩
  rcases hw with hx | hy | hz
  · rw [← D.center_vertex hl ex hx]; simp
  · rw [← D.center_vertex hl ey hy]; simp
  · rw [← D.center_vertex hm fz hz]; simp

/-- No three edges with three distinct intersection witnesses can have
no witness in the common intersection (Cooper–Mubayi triangle). -/
theorem no_triangle {e f g : Set V} {x y z : V}
    (he : D.Edge e) (hf : D.Edge f) (hg : D.Edge g)
    (ex : x ∈ e) (ey : y ∈ e) (fy : y ∈ f) (fz : z ∈ f)
    (gz : z ∈ g) (gx : x ∈ g) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (empty : ({x,y,z} : Set V) ∩ e ∩ f ∩ g = ∅) : False := by
  obtain ⟨w,hwi,hwe,hwf,hwg⟩ := D.common_vertex he hf hg ex ey fy fz gz gx xy yz zx
  have hw : w ∈ ({x,y,z} : Set V) ∩ e ∩ f ∩ g := ⟨⟨⟨hwi,hwe⟩,hwf⟩,hwg⟩
  rw [empty] at hw
  exact hw

end Data
end Fibers

/- Scalar estimates for the lower bound. The finite sampling arguments
below supply the probability estimates used in line_bound. -/
open Finset Real
noncomputable section
namespace Fibers
variable {P : Type} [DecidableEq P]

lemma cut (F : Finset P) (w : P → ℝ) (t b : ℝ) (ht : 0 < t)
    (hw : ∀ x, w x ≤ b) (h : t ≤ ∑ x ∈ F, w x) :
    ∃ A ⊆ F, t ≤ ∑ x ∈ A, w x ∧ ∑ x ∈ A, w x < t+b := by
  let G := F.powerset.filter (fun A => t ≤ ∑ x ∈ A, w x)
  have hF : F ∈ G := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image G Finset.card ⟨F,hF⟩
  obtain ⟨ha,hs⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp ha,hs,?_⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ from by
    intro he
    rw [he,sum_empty] at hs
    exact ht.not_ge hs)
  have lt : ∑ y ∈ A.erase x, w y < t := by
    by_contra! no
    have sub : A.erase x ⊆ F := (erase_subset _ _).trans (mem_powerset.mp ha)
    exact (card_erase_lt_of_mem hx).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr sub,no⟩))
  rw [← sum_erase_add _ _ hx]
  exact add_lt_add_of_lt_of_le lt (hw x)

/-- The sets of fibers are A, B and the remaining fibers. -/
theorem partition (F : Finset P) (w : P → ℝ) (k b : ℝ)
    (hb : 0 < b) (hw : ∀ x, w x ≤ b) (hk : 8*b ≤ k) (h : ∑ x ∈ F, w x = k) :
    ∃ A ⊆ F, ∃ B ⊆ F \ A, k/4 ≤ ∑ x ∈ A, w x ∧ k/4 ≤ ∑ x ∈ B, w x ∧
      k/4 ≤ ∑ x ∈ (F \ A) \ B, w x := by
  obtain ⟨A,ha,la,ua⟩ := cut F w (k/4) b (by linarith) hw (by linarith)
  have h1 := sum_sdiff (f := w) ha
  obtain ⟨B,hh,lb,ub⟩ := cut (F \ A) w (k/4) b (by linarith) hw (by linarith)
  exact ⟨A,ha,B,hh,la,lb,by linarith [sum_sdiff (f := w) hh]⟩

lemma exp_recip {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1/(z+1) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by linarith) (add_one_le_exp _)

lemma avoid {p : ℝ} (hp : p ≤ 1) (n : ℕ) :
    (1-p)^n ≤ exp (-(n*p)) := by
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _

lemma small {z p : ℝ} (hz : 0 < z) (hu : z ≤ 1) (hp : p ≤ z/4) :
    z/4 ≤ 1-exp (-z)-p := by
  have le : 1/(z+1) ≤ 1-z/2 := by
    rw [div_le_iff₀ (by linarith : 0 < z+1)]
    nlinarith
  linarith [exp_recip hz.le]

lemma color {u : ℝ} (hu : 1/2 ≤ u) : (1:ℝ)/9 ≤ (1-exp (-u))^2 := by
  have h1 : 1/(u+1) ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith : 0 < u+1)]
    linarith
  have h2 : 1/3 ≤ 1-exp (-u) := by linarith [exp_recip (by linarith : 0 ≤ u)]
  nlinarith

lemma large {z u : ℝ} (hz : 1 ≤ z) (hu : 4*z ≤ u) :
    exp (-z) + 2*exp (-u) ≤ exp (-z/2) := by
  have h3 : exp (-(3*z)) ≤ 1/4 := by
    refine (exp_recip (by linarith : 0 ≤ 3*z)).trans ?_
    apply one_div_le_one_div_of_le <;> linarith
  have h4 : 1+2*exp (-(3*z)) ≤ exp (z/2) := by linarith [add_one_le_exp (z/2)]
  calc
    _ ≤ exp (-z) + 2*exp (-(4*z)) := by linarith [exp_le_exp.mpr (neg_le_neg hu)]
    _ = exp (-z) * (1+2*exp (-(3*z))) := by
      rw [show -(4*z) = -z + -(3*z) by ring,exp_add]; ring
    _ ≤ exp (-z) * exp (z/2) := mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    _ = exp (-z/2) := by rw [← exp_add]; congr 1; ring

/-- M denotes the probability of missing a fixed subset of size k.
The good-center estimate and the large-k union bound are the inputs. -/
theorem line_bound {M k b q : ℝ} (hb : 8 ≤ b) (hq : 4*b^3 ≤ q) (hk : 8*b ≤ k)
    (good : 0 ≤ 1 - exp (-(k*b/(4*q))) - 4*b/q →
      M ≤ 1 - (1 - exp (-(k*b/(4*q))) - 4*b/q) * (1-exp (-(k/(16*b))))^2)
    (automatic : 8*b^2 ≤ k → M ≤ exp (-(k*b/(4*q))) + 2*exp (-(k/(16*b)))) :
    M ≤ exp (-(k*b/(144*q))) := by
  have bp : 0 < b := by linarith
  have qp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have kp : 0 < k := by linarith
  let z := k*b/(4*q)
  let u := k/(16*b)
  have zp : 0 < z := by unfold z; positivity
  have up : 1/2 ≤ u := by unfold u; rw [le_div_iff₀ (by positivity : 0 < 16*b)]; linarith
  rw [show -(k*b/(144*q)) = -z/36 by unfold z; ring]
  by_cases h : z ≤ 1
  · have hp : 4*b/q ≤ z/4 := by
      unfold z
      field_simp
      linarith
    have hh := small zp h hp
    have g := good (by change 0 ≤ 1 - exp (-z) - 4*b/q; linarith)
    have a := mul_le_mul hh (color up) (by norm_num)
      (by linarith : 0 ≤ 1-exp (-z)-4*b/q)
    change M ≤ 1 - (1-exp (-z)-4*b/q) * (1-exp (-u))^2 at g
    linarith [add_one_le_exp (-z/36)]
  · have h1 : 1 < z := lt_of_not_ge h
    have h2 : 4*q < k*b := by
      unfold z at h1
      rw [lt_div_iff₀ (by positivity : 0 < 4*q)] at h1
      linarith
    have h3 : 8*b^2 ≤ k := by
      apply le_of_mul_le_mul_right _ bp
      nlinarith [show 0 < b^3 by positivity]
    have h4 : 4*z ≤ u := by
      unfold z u
      field_simp
      nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ b-4 by linarith)]
    exact (automatic h3).trans ((large h1.le h4).trans (exp_le_exp.mpr (by linarith)))

end Fibers
end

/- All variables that represent probabilities are real. The lemma
line_estimate isolates the input from centers and color choices. -/
noncomputable section
namespace Fibers
open Finset Real

/-- Bounding each successive probability of avoidance, conditional on
avoidance so far, bounds the probability of missing all the centers. -/
theorem without_replacement (p : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (p0 : p 0 = 1) (hr : r ≤ 1)
    (step : ∀ i < n, p (i+1) ≤ p i * (1-r)) :
    p n ≤ exp (-(n*r)) := by
  suffices ∀ j ≤ n, p j ≤ (1-r)^j from (this n le_rfl).trans (avoid hr n)
  intro j
  induction j with
  | zero => simp [p0]
  | succ i ih =>
    intro h
    rw [pow_succ]
    exact (step _ h).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith))

/-- If A and B are the conditional probabilities of the two independent
color hits, the conditional probability of failure is at most 1-A*B. -/
lemma colors (b k M A B : ℝ) (i j : ℕ) (hb : 8 ≤ b) (hk : 8*b ≤ k)
    (hi : k/8 ≤ i) (hj : k/8 ≤ j)
    (ha : 1-(1-1/(2*b))^i ≤ A) (hb' : 1-(1-1/(2*b))^j ≤ B)
    (hm : M ≤ 1-A*B) :
    M ≤ 1-(1-exp (-(k/(16*b))))^2 := by
  have bp : 0 < b := by linarith
  have kp : 0 < k := by linarith
  have r : 1/(2*b) ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < 2*b)]; linarith
  have h : ∀ l : ℕ, k/8 ≤ l → (1-1/(2*b))^l ≤ exp (-(k/(16*b))) := by
    intro l hl
    refine (avoid r l).trans (exp_le_exp.mpr (neg_le_neg ?_))
    field_simp
    linarith
  have nn : 0 ≤ 1-exp (-(k/(16*b))) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have ha1 := (sub_le_sub_left (h i hi) 1).trans ha
  have hb1 := (sub_le_sub_left (h j hj) 1).trans hb'
  rw [sq]
  exact hm.trans (sub_le_sub_left (mul_le_mul ha1 hb1 nn (nn.trans ha1)) _)

/-- Weighted mean, over the choices of centers on one line. -/
def avg {ι : Type} [Fintype ι] (p x : ι → ℝ) := ∑ i, p i * x i

variable {ι : Type} [Fintype ι]
/-- C indicates no center in X₀, D and E are the fractions of centers
in X₁ and X₂. F is the conditional probability of missing the triple.
Inputs include the no-center estimate, the marginal center bounds and
the success estimate when enough vertices remain to receive colors. -/
theorem line_estimate (p C D E F : ι → ℝ) (k b q : ℝ)
    (hb : 8 ≤ b) (hq : 4*b^3 ≤ q) (hk : 8*b ≤ k)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (flag : ∀ i, C i = 0 ∨ C i = 1)
    (dn : ∀ i, 0 ≤ D i) (en : ∀ i, 0 ≤ E i) (triv : ∀ i, F i ≤ 1)
    (miss : avg p C ≤ exp (-(k*b/(4*q)))) (d : avg p D ≤ b/q) (e : avg p E ≤ b/q)
    (few : 8*b^2 ≤ k → ∀ i, D i ≤ 1/2 ∧ E i ≤ 1/2)
    (hit : ∀ i, C i = 0 → D i ≤ 1/2 → E i ≤ 1/2 →
      F i ≤ 1-(1-exp (-(k/(16*b))))^2) :
    avg p F ≤ exp (-(k*b/(144*q))) := by
  let a := exp (-(k/(16*b)))
  let u := (1-a)^2
  have hu : 0 ≤ u := sq_nonneg _
  have pos : 0 ≤ a := (exp_pos _).le
  change ∀ i, _ → _ → _ → F i ≤ 1-u at hit
  apply line_bound hb hq hk
  · intro _
    have bound : ∀ i, F i ≤ (1-u) + u * C i + 2*u * D i + 2*u * E i := by
      intro i
      have d0 := mul_nonneg hu (dn i)
      have e0 := mul_nonneg hu (en i)
      rcases flag i with ci|ci
      · by_cases di : D i ≤ 1/2
        · by_cases ei : E i ≤ 1/2
          · rw [ci]; linarith [hit i ci di ei]
          · rw [ci]; nlinarith [triv i]
        · rw [ci]; nlinarith [triv i]
      · rw [ci]; linarith [triv i]
    have hh : avg p F ≤ (1-u) + u * avg p C + 2*u * avg p D + 2*u * avg p E := by
      calc
        _ ≤ ∑ i, p i * ((1-u) + u * C i + 2*u * D i + 2*u * E i) :=
          sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bound i) (hp i))
        _ = _ := by
          unfold avg
          simp only [mul_add,sum_add_distrib,←sum_mul,total,one_mul]
          simp only [mul_sum]
          simp only [mul_left_comm (p _) u, mul_left_comm (p _) (2*u)]
    change avg p F ≤ 1 - _ * u
    rw [mul_div_assoc 4 b q]
    linarith only [hh,mul_le_mul_of_nonneg_left miss hu, mul_le_mul_of_nonneg_left d hu,
      mul_le_mul_of_nonneg_left e hu]
  · intro wide
    have h : ∀ i, F i ≤ C i + 2*a := by
      intro i
      rcases flag i with ci|ci
      · have h := hit i ci (few wide i).1 (few wide i).2
        unfold u at h
        nlinarith
      · linarith [triv i]
    calc
      _ ≤ ∑ i, p i * (C i + 2*a) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))
      _ = avg p C + 2*a := by simp only [avg,mul_add,sum_add_distrib,←sum_mul,total,one_mul]
      _ ≤ _ := add_le_add_left miss _

end Fibers
end

/- This argument takes the incidence counts, line bounds, and the counts
of possible vertex sets as inputs. It uses the crude
estimate n^m for the number of sets instead of the binomial estimate. -/
open Finset Real
noncomputable section
namespace Fibers
variable {L S V : Type} [Fintype L] [Fintype S]

theorem incidences (U : Finset V) (q : ℝ) (I : V → L → ℝ)
    (degree : ∀ v ∈ U, ∑ l, I v l = q) :
    ∑ l, (∑ v ∈ U, I v l) = q * U.card := by
  rw [sum_comm, sum_congr rfl degree, sum_const, nsmul_eq_mul, mul_comm]

/-- A fixed m-set. Entries below the cutoff only cost 8b per line. -/
theorem fixed_set (q b m : ℝ) (k p : L → ℝ)
    (hq : 0 < q) (hb : 0 < b) (hm : m = 16*b*q^2)
    (hl : (Fintype.card L : ℝ) = q^3)
    (inc : ∑ l, k l = q*m) (hp : ∀ l, 0 ≤ p l) (unit : ∀ l, p l ≤ 1)
    (est : ∀ l, 8*b ≤ k l → p l ≤ exp (-(k l*b/(144*q)))) :
    ∏ l, p l ≤ exp (-(b*m/288)) := by
  let g (l : L) := if 8*b ≤ k l then k l else 0
  have h : q*m/2 ≤ ∑ l, g l := by
    have lo : ∀ l, k l - 8*b ≤ g l := by
      intro l
      unfold g
      split <;> linarith
    have s := sum_le_sum (s := (univ : Finset L)) (fun l _ => lo l)
    rw [sum_sub_distrib,inc,sum_const,card_univ,nsmul_eq_mul,hl,hm] at s
    rw [hm]
    linarith
  have bound : ∀ l, p l ≤ exp (-(g l * b/(144*q))) := by
    intro l
    by_cases u : 8*b ≤ k l
    · simpa only [g,ite_eq_left u] using est l u
    · simpa [g,u] using unit l
  calc
    _ ≤ ∏ l, exp (-(g l * b/(144*q))) :=
      prod_le_prod₀ (fun l _ => hp l) (fun l _ => bound l)
    _ ≤ _ := by
      rw [←exp_sum,exp_le_exp,sum_neg_distrib,neg_le_neg_iff]
      simp only [div_eq_mul_inv _ (144*q),←sum_mul]
      rw [← div_eq_mul_inv]
      apply le_trans _ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hb.le) (by positivity : 0 ≤ 144*q))
      field_simp
      linarith

/-- First moment strictly below one. The hypothesis count follows by
listing the vertices of each set in order, so at most n^m lists occur. -/
theorem total (q b : ℝ) (m : ℕ) (k p : S → L → ℝ)
    (hq : 1 < q) (hb : 1024 * log q ≤ b) (size : 4*b^3 ≤ q)
    (hm : (m : ℝ) = 16*b*q^2) (hl : (Fintype.card L : ℝ) = q^3)
    (count : (Fintype.card S : ℝ) ≤ (b*q^3)^m)
    (inc : ∀ s, ∑ l, k s l = q*m)
    (hp : ∀ s l, 0 ≤ p s l) (unit : ∀ s l, p s l ≤ 1)
    (est : ∀ s l, 8*b ≤ k s l → p s l ≤ exp (-(k s l*b/(144*q)))) :
    ∑ s, ∏ l, p s l < 1 := by
  have lq := log_pos hq
  have qp : 0 < q := by linarith
  have bp : 0 < b := by linarith
  have mp : 0 < (m : ℝ) := by rw [hm]; positivity
  have lb : 3 * log b ≤ log q := by
    have h : b^3 ≤ q := by linarith
    have l := log_le_log (by positivity) h
    rw [Real.log_pow] at l
    norm_num at l
    exact l
  have small : log (b*q^3) < b/288 := by
    rw [log_mul bp.ne' (by positivity),Real.log_pow]
    norm_num
    linarith
  calc
    _ ≤ ∑ _s : S, exp (-(b*m/288)) :=
      sum_le_sum (fun s _ => fixed_set q b m _ _ qp bp hm hl (inc s) (hp s) (unit s) (est s))
    _ = Fintype.card S * exp (-(b*m/288)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (b*q^3)^m * exp (-(b*m/288)) := mul_le_mul_of_nonneg_right count (exp_pos _).le
    _ = exp (m*log (b*q^3) + -(b*m/288)) := by
      rw [exp_add,exp_nat_mul,exp_log (by positivity : 0 < b*q^3)]
    _ < 1 := exp_lt_one_iff.mpr (by linarith [mul_lt_mul_of_pos_left small mp])

end Fibers
end

namespace Fibers
open Finset Real
noncomputable section
variable {L S : Type} [Fintype L] [DecidableEq L] [Fintype S]
variable {Ω : L → Type} [∀ l, Fintype (Ω l)]

/-- For each line l the choices are Ω l with weights w l. For s a
candidate vertex set, hit s l a means that choice a supplies a triple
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

/-- The global existence step conditional only on the size parameters,
incidences and line estimates. -/
theorem existence (q b : ℝ) (m : ℕ) (k : S → L → ℝ)
    (hq : 1 < q) (hb : 1024 * log q ≤ b) (size : 4*b^3 ≤ q)
    (hm : (m : ℝ) = 16*b*q^2) (hl : (Fintype.card L : ℝ) = q^3)
    (count : (Fintype.card S : ℝ) ≤ (b*q^3)^m)
    (inc : ∀ s, ∑ l, k s l = q*m)
    (w : ∀ l, Ω l → ℝ) (hit : S → ∀ l, Ω l → Prop)
    [∀ s l a, Decidable (hit s l a)]
    (wn : ∀ l a, 0 ≤ w l a) (wt : ∀ l, ∑ a, w l a = 1)
    (est : ∀ s l, 8*b ≤ k s l →
      ∑ a, (if hit s l a then 0 else w l a) ≤ exp (-(k s l*b/(144*q)))) :
    ∃ f : ∀ l, Ω l, ∀ s, ∃ l, hit s l (f l) := by
  let p (s : S) (l : L) := ∑ a, (if hit s l a then 0 else w l a)
  have pn : ∀ s l, 0 ≤ p s l := by
    intro s l
    apply sum_nonneg
    intro a _
    split <;> simp [wn]
  have pu : ∀ s l, p s l ≤ 1 := by
    intro s l
    refine le_trans ?_ (wt l).le
    apply sum_le_sum
    intro a _
    split <;> simp [wn]
  exact simultaneous w hit wn wt (total q b m k p hq hb size hm hl count inc pn pu est)
end
end Fibers

/- Exact counting on a uniform c-subset. V is the set of vertices over
one line. We may also work with a proper subset W of the ambient type. -/
noncomputable section
open Finset Real
namespace Fibers

lemma choose_step {n i : ℕ} (hi : i ≤ n) :
    (n.choose (i+1) : ℝ) = n.choose i * ((n:ℝ)-i)/((i:ℝ)+1) := by
  rw [eq_div_iff (by positivity : (i:ℝ)+1 ≠ 0)]
  have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq n i)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] using h

/-- Drawing c objects without replacement from n, all inside a set of a. -/
lemma choose_ratio {a n c : ℕ} (hn : 0 < n) (ha : a ≤ n) (hc : c ≤ n) :
    (a.choose c : ℝ) / n.choose c ≤ ((a:ℝ)/n)^c := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  induction c with
  | zero => simp
  | succ i ih =>
    by_cases h : i+1 ≤ a
    · have i1 : i ≤ n := by omega
      have i2 : i ≤ a := by omega
      have ip : (i:ℝ) < n := by exact_mod_cast (show i < n by omega)
      have dp : 0 < (n:ℝ)-i := sub_pos.mpr ip
      have hna : (a:ℝ) ≤ n := by exact_mod_cast ha
      have hia : (i:ℝ) ≤ a := by exact_mod_cast i2
      have r : ((a:ℝ)-i)/(n-i) ≤ (a:ℝ)/n := by
        rw [div_le_div_iff₀ dp np]
        nlinarith [mul_le_mul_of_nonneg_left hna (Nat.cast_nonneg (α := ℝ) i)]
      rw [choose_step i1,choose_step i2,pow_succ]
      have nz : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos i1
      calc
        _ = ((a.choose i:ℝ)/n.choose i)*(((a:ℝ)-i)/(n-i)) := by field_simp
        _ ≤ _ := mul_le_mul (ih i1) r (div_nonneg (sub_nonneg.mpr hia) dp.le) (by positivity)
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < i+1),Nat.cast_zero,zero_div]
      positivity

variable {V : Type} [DecidableEq V]

abbrev Pool (W : Finset V) (c : ℕ) := ↥(W.powersetCard c)
def wt (W : Finset V) (c : ℕ) (_ : Pool W c) : ℝ := 1 / W.card.choose c
omit [DecidableEq V] in
lemma wt_sum (W : Finset V) {c : ℕ} (hc : c ≤ W.card) : ∑ C, wt W c C = 1 := by
  have h : (0:ℝ) < W.card.choose c := by exact_mod_cast Nat.choose_pos hc
  simp only [wt,sum_const,card_univ,Fintype.card_coe,card_powersetCard,nsmul_eq_mul]
  field_simp

omit [DecidableEq V] in
lemma weighted (W : Finset V) (c : ℕ) (f : Finset V → ℝ) :
    avg (wt W c) (fun C => f C.val) =
      (∑ C ∈ W.powersetCard c, f C) / (W.card.choose c : ℝ) := by
  unfold avg wt
  rw [←mul_sum, sum_coe_sort (W.powersetCard c) f]
  ring

theorem center_avoid {W X : Finset V} (hX : X ⊆ W) {c : ℕ} :
    avg (wt W c) (fun C => if Disjoint C.val X then 1 else 0) =
      ((W.card-X.card).choose c : ℝ) / W.card.choose c := by
  have hf : (W.powersetCard c).filter (fun C => Disjoint C X) = (W \ X).powersetCard c := by
    ext C
    simp only [mem_filter,mem_powersetCard,subset_sdiff]
    tauto
  rw [weighted W c (fun C => if Disjoint C X then 1 else 0),
      sum_boole,hf,card_powersetCard,card_sdiff_of_subset hX]

lemma one_site {W : Finset V} {x : V} (hx : x ∈ W) {c : ℕ}
    (hp : 0 < c) (hc : c ≤ W.card) :
    (∑ C ∈ W.powersetCard c, if x ∈ C then (1:ℝ) else 0) * W.card =
      (W.card.choose c : ℝ) * c := by
  have h0 := card_filter_powersetCard_subset ({x} : Finset V) W c
    (singleton_subset_iff.mpr hx) (by rw [card_singleton]; omega)
  simp only [card_singleton,singleton_subset_iff] at h0
  rw [sum_boole,h0]
  have h : (W.card-1).choose (c-1) * W.card = W.card.choose c * c := by
    have h1 := Nat.add_one_mul_choose_eq (W.card-1) (c-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ W.card),Nat.sub_add_cancel hp] at h1
    rw [mul_comm]
    exact h1
  exact_mod_cast h

def frac (X C : Finset V) : ℝ := ((X ∩ C).card:ℝ) / X.card

theorem center_fraction {W X : Finset V} (hX : X ⊆ W) (hx : 0 < X.card)
    {c : ℕ} (hp : 0 < c) (hc : c ≤ W.card) :
    avg (wt W c) (fun C => frac X C.val) = (c:ℝ)/W.card := by
  have nx : (0:ℝ) < X.card := by exact_mod_cast hx
  have nw : (0:ℝ) < W.card := by exact_mod_cast hp.trans_le hc
  have nz : (0:ℝ) < W.card.choose c := by exact_mod_cast Nat.choose_pos hc
  have h : ∀ C : Finset V, ((X ∩ C).card:ℝ) = ∑ x ∈ X, if x ∈ C then (1:ℝ) else 0 := by
    intro C
    rw [sum_boole,filter_mem_eq_inter]
  have e : (∑ C ∈ W.powersetCard c, ((X ∩ C).card:ℝ)) * W.card =
      (X.card:ℝ) * (W.card.choose c * (c:ℝ)) := by
    simp_rw [h]
    rw [sum_comm,sum_mul]
    simp only [sum_congr rfl (fun x hx' => one_site (hX hx') hp hc),sum_const,nsmul_eq_mul]
  rw [weighted W c (frac X)]
  unfold frac
  simp only [div_eq_mul_inv,←sum_mul]
  field_simp
  linarith only [e]
end Fibers
end

/- Exact finite products for the color step. We give every vertex a color
and ignore colors at centers. The restriction to noncenters therefore has
the required product distribution. -/
noncomputable section
open Finset Real
namespace Fibers
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
def palette (K : Type) [Fintype K] : ℝ := 1/(Fintype.card K : ℝ)
def colorWt (_ : V → K) : ℝ := ∏ _ : V, palette K

omit [DecidableEq K] in
theorem independent_colors (f : V → K → ℝ) :
    avg (@colorWt V K _ _) (fun g => ∏ x, f x (g x)) =
      ∏ x, ∑ a, palette K * f x a := by
  unfold avg colorWt
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun _ _ => (prod_mul_distrib).symm)

omit [DecidableEq V] [DecidableEq K] in
lemma norm_color (hk : 0 < Fintype.card K) :
    ∑ _ : K, palette K = 1 := by
  have h : 0 < (Fintype.card K : ℝ) := by exact_mod_cast hk
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold palette
  field_simp

omit [DecidableEq K] in
lemma color_sum (hk : 0 < Fintype.card K) : ∑ g : V → K, colorWt g = 1 := by
  unfold colorWt
  rw [←Fintype.prod_sum (κ := fun _ : V => K) (fun _ _ => palette K)]
  simp [norm_color hk]

def mask (X : Finset V) (a : K) (x : V) (y : K) : ℝ :=
  if x ∈ X ∧ y=a then 0 else 1
def missed (X : Finset V) (a : K) (g : V → K) : ℝ :=
  ∏ x, mask X a x (g x)
def found (X : Finset V) (a : K) (g : V → K) : Prop := ∃ x ∈ X, g x=a

omit [Fintype K] in
lemma missed_formula (X : Finset V) (a : K) (g : V → K) [Decidable (found X a g)] :
    missed X a g = if found X a g then 0 else 1 := by
  unfold missed mask
  split
  · next h =>
      obtain ⟨x,hx,ha⟩ := h
      exact prod_eq_zero (mem_univ x) (ite_eq_left ⟨hx,ha⟩)
  · next h =>
      exact prod_eq_one (fun x _ => ite_eq_right (fun hx => h ⟨x,hx.1,hx.2⟩))

omit [Fintype V] in
lemma mask_mass (X : Finset V) (a : K) (x : V) :
    ∑ y : K, palette K * mask X a x y = if x ∈ X then 1 - palette K else 1 := by
  have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨a⟩
  by_cases hx : x ∈ X
  · have aux : ∀ y : K, palette K * mask X a x y =
        palette K - (if y=a then palette K else 0) := by
      intro y
      by_cases hy : y=a <;> simp [mask,hx,hy]
    simp_rw [aux]
    rw [sum_sub_distrib,norm_color hk]
    simp [hx]
  · simp [mask,hx,norm_color hk]

lemma miss_prob (X : Finset V) (a : K) :
    avg colorWt (missed X a) = (1-palette K)^X.card := by
  rw [show missed X a = (fun g => ∏ x, mask X a x (g x)) from rfl,independent_colors]
  simp_rw [mask_mass]
  rw [← prod_filter]
  simp

lemma disjoint_mass {X Y : Finset V} (h : Disjoint X Y) (a b : K) :
    avg colorWt (fun g => missed X a g * missed Y b g) =
      avg colorWt (missed X a) * avg colorWt (missed Y b) := by
  have hh : ∀ x : V,
      ∑ y : K, palette K * (mask X a x y * mask Y b x y) =
       (∑ y : K, palette K * mask X a x y) * (∑ y : K, palette K * mask Y b x y) := by
    intro x
    have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨a⟩
    by_cases hx : x ∈ X
    · have hy := disjoint_left.mp h hx
      simp [mask,hy,norm_color hk]
    · simp [mask,hx,norm_color hk]
  unfold missed
  simp_rw [← prod_mul_distrib]
  rw [independent_colors (fun x y => mask X a x y * mask Y b x y),
    independent_colors (mask X a),independent_colors (mask Y b),←prod_mul_distrib]
  exact prod_congr rfl (fun x _ => hh x)

/-- A retained edge is guaranteed by a hit of each prescribed color in
disjoint noncenter sets. Other ways of finding an edge only help. -/
theorem colors_exact {X Y : Finset V} (h : Disjoint X Y) (a b : K)
    (fail : (V → K) → ℝ) (u : ∀ g, fail g ≤ 1)
    (hit : ∀ g, found X a g → found Y b g → fail g ≤ 0) :
    avg colorWt fail ≤ 1-(1-(1-palette K)^X.card)*(1-(1-palette K)^Y.card) := by
  classical
  have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨a⟩
  let f := missed X a
  let g := missed Y b
  have hh : ∀ t, fail t ≤ f t + g t - f t * g t := by
    intro t
    unfold f g
    rw [missed_formula,missed_formula]
    by_cases ha : found X a t
    · by_cases hb : found Y b t
      · simpa [ha,hb] using hit t ha hb
      · simpa [ha,hb] using u t
    · simp [ha,u]
  calc
    _ ≤ avg colorWt (fun t => f t + g t - f t * g t) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hh t)
        (prod_nonneg fun _ _ => by unfold palette; positivity))
    _ = avg colorWt f + avg colorWt g - avg colorWt (fun t => f t * g t) := by
      simp only [avg,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    _ = _ := by
      unfold f g
      rw [disjoint_mass h,miss_prob,miss_prob]
      ring
end Fibers
end

/- On a line, X, Y, Z are the three pieces of the candidate set.
The targets may depend on all center locations but never on the
colors. They need not be random. -/
noncomputable section
open Finset Real
namespace Fibers
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]

omit [Fintype V] in
lemma miss_zero {W X : Finset V} {q b k : ℝ} {c : ℕ}
    (hw : (W.card:ℝ) = q*b) (hc : (c:ℝ) = b^2)
    (hp : 0 < b) (qp : 0 < q) (hwc : c ≤ W.card)
    (sx : X ⊆ W) (hx : k/4 ≤ X.card) :
    avg (wt W c) (fun C => if Disjoint C.val X then 1 else 0) ≤
      exp (-(k*b/(4*q))) := by
  have hw' : (0:ℝ) < W.card := by rw [hw]; positivity
  have wp : 0 < W.card := by exact_mod_cast hw'
  have wx : X.card ≤ W.card := card_le_card sx
  rw [center_avoid sx]
  refine (choose_ratio wp (Nat.sub_le W.card X.card) hwc).trans ?_
  rw [Nat.cast_sub wx,sub_div,div_self hw'.ne']
  have t : (X.card:ℝ)/W.card ≤ 1 := (div_le_one hw').mpr (by exact_mod_cast wx)
  refine (avoid t c).trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [hc,hw]
  field_simp
  linarith

omit [Fintype V] in
lemma center_few {k b : ℝ} {C Y : Finset V}
    (hc : (C.card:ℝ) = b^2) (hy : k/4 ≤ Y.card) (kp : 0 < k) (large : 8*b^2 ≤ k) :
    frac Y C ≤ 1/2 := by
  have t : ((Y ∩ C).card:ℝ) ≤ C.card := by exact_mod_cast card_le_card inter_subset_right
  unfold frac
  rw [div_le_iff₀ (by linarith : (0:ℝ) < Y.card)]
  linarith

omit [Fintype V] in
lemma left_over {Y C : Finset V} {k : ℝ} (h : frac Y C ≤ 1/2)
    (hp : 0 < k) (hy : k/4 ≤ Y.card) : k/8 ≤ (Y \ C).card := by
  unfold frac at h
  rw [div_le_iff₀ (by linarith : (0:ℝ) < Y.card)] at h
  have hc : ((Y ∩ C).card:ℝ) + (Y \ C).card = Y.card := by
    exact_mod_cast card_inter_add_card_sdiff Y C
  linarith

/-- We test for a center in X together with correctly colored
noncenters in Y and Z. This event suffices because different parts
use disjoint fibers in the application. -/
def test {W : Finset V} {c : ℕ} (X Y Z : Finset V)
    (a d : Pool W c → V → K) (C : Pool W c) (g : V → K) : Prop :=
  ∃ x ∈ X ∩ C.val, found (Y \ C.val) (a C x) g ∧ found (Z \ C.val) (d C x) g

open scoped Classical in
theorem local_test {W X Y Z : Finset V} {q b k : ℝ} {c : ℕ}
    (hw : (W.card:ℝ) = q*b) (hc : (c:ℝ) = b^2) (colors_card : (Fintype.card K:ℝ) = 2*b)
    (hb : 8 ≤ b) (hq : 4*b^3 ≤ q) (hk : 8*b ≤ k)
    (sx : X ⊆ W) (sy : Y ⊆ W) (sz : Z ⊆ W)
    (hx : k/4 ≤ X.card) (hy : k/4 ≤ Y.card) (hz : k/4 ≤ Z.card)
    (sep : Disjoint Y Z) (a d : Pool W c → V → K) :
    avg (wt W c) (fun C => avg colorWt (fun g =>
      if test X Y Z a d C g then 0 else 1)) ≤ exp (-(k*b/(144*q))) := by
  have bp : 0 < b := by linarith
  have qp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have kp : 0 < k := by linarith
  have color_pos : 0 < Fintype.card K := by
    have h : (0:ℝ) < Fintype.card K := by linarith
    exact_mod_cast h
  have cp : 0 < c := by
    have h : (0:ℝ) < c := by rw [hc]; positivity
    exact_mod_cast h
  have hwc : c ≤ W.card := by
    have low : b ≤ q := by
      have t := mul_nonneg (show 0 ≤ b - 1 by linarith) (sq_nonneg b)
      nlinarith
    have h : (c:ℝ) ≤ W.card := by rw [hc,hw]; nlinarith
    exact_mod_cast h
  have marg : ∀ A ⊆ W, k/4 ≤ (A.card:ℝ) →
      avg (wt W c) (fun C => frac A C.val) ≤ b/q := by
    intro A sa ha
    have h : (0:ℝ) < A.card := by linarith
    rw [center_fraction sa (by exact_mod_cast h) cp hwc,hc,hw]
    field_simp
    exact le_rfl
  refine line_estimate (wt W c) (fun C => if Disjoint C.val X then 1 else 0)
    (fun C => frac Y C.val) (fun C => frac Z C.val) _ k b q hb hq hk
    (fun _ => by unfold wt; positivity) (wt_sum _ hwc)
    (fun _ => by split <;> simp) (fun _ => by unfold frac; positivity)
    (fun _ => by unfold frac; positivity) ?_
    (miss_zero hw hc bp qp hwc sx hx) (marg Y sy hy) (marg Z sz hz) ?_ ?_
  · intro C
    refine le_trans ?_ (color_sum (V := V) color_pos).le
    apply sum_le_sum
    intro g _
    dsimp only
    split
    · rw [mul_zero]
      exact prod_nonneg (fun _ _ => by unfold palette; positivity)
    · simp
  · intro large C
    have t : (C.val.card:ℝ) = b^2 := by rw [(mem_powersetCard.mp C.property).2,hc]
    exact ⟨center_few t hy kp large,center_few t hz kp large⟩
  · intro C h0 h1 h2
    have hnon : (X ∩ C.val).Nonempty := by
      rw [nonempty_iff_ne_empty,ne_eq,←disjoint_iff_inter_eq_empty,disjoint_comm]
      intro he
      simp [he] at h0
    obtain ⟨x,hx'⟩ := hnon
    have dj : Disjoint (Y \ C.val) (Z \ C.val) :=
      sep.mono sdiff_subset sdiff_subset
    have h := colors_exact dj (a C x) (d C x)
      (fun g => if test X Y Z a d C g then 0 else 1)
      (fun _ => by split <;> norm_num)
      (fun g hg hg' => by
        rw [ite_eq_left (show test X Y Z a d C g from ⟨x,hx',hg,hg'⟩)])
    unfold palette at h
    rw [colors_card] at h
    exact colors _ _ _ _ _ _ _ hb hk (left_over h1 kp hy) (left_over h2 kp hz) le_rfl le_rfl h
end Fibers
end

noncomputable section
open Finset Real
open scoped Classical
namespace Fibers

variable {V P K : Type} [Fintype V] [Fintype P] [Fintype K]
  [DecidableEq V] [DecidableEq P] [DecidableEq K]
variable {W : Finset V} {c : ℕ}

abbrev Draw (W : Finset V) (c : ℕ) (K : Type) := Pool W c × (V → K)

def prob (u : Draw W c K) : ℝ := wt W c u.1 * colorWt u.2

/-- A marked vertex and two noncenters of the required colors, all
in X, projecting to three distinct points. -/
def supplies (projection : V → P) (X : Finset V) (a d : Pool W c → V → K)
    (u : Draw W c K) : Prop :=
  ∃ x ∈ X ∩ u.1.val, ∃ y ∈ X \ u.1.val, ∃ z ∈ X \ u.1.val,
    u.2 y = a u.1 x ∧ u.2 z = d u.1 x ∧ projection x ≠ projection y ∧ projection y ≠ projection z ∧ projection z ≠ projection x

omit [DecidableEq V] [DecidableEq K] in
lemma prob_pos (u : Draw W c K) : 0 ≤ prob u := by
  exact mul_nonneg (by unfold wt; positivity) (prod_nonneg (fun _ _ => by unfold palette; positivity))

omit [DecidableEq K] in
lemma prob_sum (hc : c ≤ W.card) (hk : 0 < Fintype.card K) :
    ∑ u : Draw W c K, prob u = 1 := by
  unfold prob
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum,color_sum hk,mul_one,wt_sum W hc]

/-- The one-line inequality from uniform finite samples. The location
of each fiber may be arbitrary. Only its size inside X is used. -/
theorem one_line (projection : V → P) (X : Finset V) (sub : X ⊆ W) (a d : Pool W c → V → K)
    {q b : ℝ} (hw : (W.card:ℝ) = q*b) (hc : (c:ℝ) = b^2)
    (pal : (Fintype.card K:ℝ) = 2*b) (hb : 8 ≤ b) (hq : 4*b^3 ≤ q)
    (hk : 8*b ≤ (X.card:ℝ))
    (fib : ∀ p : P, ((X.filter fun v => projection v = p).card:ℝ) ≤ b) :
    (∑ u : Draw W c K, if supplies projection X a d u then 0 else prob u) ≤
      exp (-((X.card:ℝ)*b/(144*q))) := by
  let part (A : Finset P) := X.filter (fun v => projection v ∈ A)
  let w (p : P) := ((X.filter fun v => projection v = p).card:ℝ)
  have mass : ∀ A : Finset P, ∑ p ∈ A, w p = ((part A).card:ℝ) := by
    intro A
    unfold w part
    exact_mod_cast sum_card_fiberwise_eq_card_filter X A projection
  have hfull : ∑ p, w p = X.card := by rw [mass]; simp [part]
  obtain ⟨A,_,B,hB,h0,h1,h2⟩ := Fibers.partition univ w X.card b (by linarith) fib hk hfull
  let D := (univ \ A) \ B
  rw [mass] at h0 h1 h2
  have hw' : ∀ E, part E ⊆ W := fun E => (filter_subset _ _).trans sub
  have sep : Disjoint (part B) (part D) := by
    apply disjoint_left.mpr
    intro x hy hz
    exact (mem_sdiff.mp (mem_filter.mp hz).2).2 (mem_filter.mp hy).2
  have imp : ∀ C g, test (part A) (part B) (part D) a d C g → supplies projection X a d (C,g) := by
    rintro C g ⟨x,hx,⟨y,hy,cy⟩,⟨z,hz,cz⟩⟩
    obtain ⟨ix,ex⟩ := mem_inter.mp hx
    obtain ⟨iy,ey⟩ := mem_sdiff.mp hy
    obtain ⟨iz,ez⟩ := mem_sdiff.mp hz
    obtain ⟨xx,xa⟩ := mem_filter.mp ix
    obtain ⟨yy,yb⟩ := mem_filter.mp iy
    obtain ⟨zz,zd⟩ := mem_filter.mp iz
    have ya := (mem_sdiff.mp (hB yb)).2
    have za := (mem_sdiff.mp (mem_sdiff.mp zd).1).2
    have zb := (mem_sdiff.mp zd).2
    exact ⟨x,mem_inter.mpr ⟨xx,ex⟩,y,mem_sdiff.mpr ⟨yy,ey⟩,z,mem_sdiff.mpr ⟨zz,ez⟩,cy,cz,
      fun h => ya (h ▸ xa),fun h => zb (h ▸ yb),fun h => za (h.symm ▸ xa)⟩
  have hs := local_test hw hc pal hb hq hk (hw' A) (hw' B) (hw' D) h0 h1 h2 sep a d
  refine le_trans ?_ hs
  rw [Fintype.sum_prod_type]
  unfold avg
  apply sum_le_sum
  intro C _
  rw [mul_sum]
  apply sum_le_sum
  intro g _
  have h := prob_pos (W := W) (c := c) (K := K) (C,g)
  by_cases t : test (part A) (part B) (part D) a d C g
  · simp [imp C g t,t]
  · by_cases e : supplies projection X a d (C,g)
    · simpa [e,t,prob] using h
    · simp [e,t,prob]
end Fibers
end

noncomputable section
open Finset Real
open scoped Classical
namespace Fibers
variable {V P K L : Type} [Fintype V] [Fintype P] [Fintype K] [Fintype L]
  [DecidableEq V] [DecidableEq P] [DecidableEq K] [DecidableEq L]

/-- All the candidate sets at once. Choices on overlapping lines are
independent even though the vertex names used by them are the same. -/
theorem all_sets (projection : V → P) (W : L → Finset V)
    {c m : ℕ} {b q : ℝ}
    (a d : ∀ l, Pool (W l) c → V → K)
    (hb : 8 ≤ b) (hq : 4*b^3 ≤ q) (hlog : 1024*log q ≤ b)
    (hc : (c:ℝ) = b^2) (hm : (m:ℝ) = 16*b*q^2)
    (hv : (Fintype.card V:ℝ) = b*q^3) (hl : (Fintype.card L:ℝ) = q^3)
    (pal : (Fintype.card K:ℝ) = 2*b)
    (hw : ∀ l, ((W l).card:ℝ) = q*b)
    (deg : ∀ v : V, (∑ l, if v ∈ W l then (1:ℝ) else 0) = q)
    (fib : ∀ p : P, ((univ.filter fun v => projection v = p).card:ℝ) ≤ b) :
    ∃ f : ∀ l, Draw (W l) c K, ∀ S : Finset V, S.card = m →
        ∃ l, supplies projection (S ∩ W l) (a l) (d l) (f l) := by
  let Y := Pool (univ : Finset V) m
  let k := fun (s : Y) (l : L) => ((s.val ∩ W l).card:ℝ)
  let event := fun (s : Y) (l : L) (u : Draw (W l) c K) =>
    supplies projection (s.val ∩ W l) (a l) (d l) u
  have low : b ≤ q := by
    have t := mul_nonneg (show 0 ≤ b - 1 by linarith) (sq_nonneg b)
    nlinarith
  have count : (Fintype.card Y:ℝ) ≤ (b*q^3)^m := by
    unfold Y Pool
    rw [Fintype.card_coe,card_powersetCard,card_univ,←hv]
    exact_mod_cast Nat.choose_le_pow (Fintype.card V) m
  have inc : ∀ s, ∑ l, k s l = q*m := by
    intro s
    have h := incidences s.val q (fun v l => if v ∈ W l then (1:ℝ) else 0) (fun v _ => deg v)
    rw [(mem_powersetCard.mp s.property).2] at h
    simpa only [k,sum_boole,filter_mem_eq_inter] using h
  have norm : ∀ l, ∑ u : Draw (W l) c K, prob u = 1 := by
    intro l
    apply prob_sum
    · have t : (c:ℝ) ≤ (W l).card := by rw [hc,hw]; nlinarith
      exact_mod_cast t
    · have t : (0:ℝ) < Fintype.card K := by linarith
      exact_mod_cast t
  have bound : ∀ s l, 8*b ≤ k s l →
      (∑ u, if event s l u then 0 else prob u) ≤ exp (-(k s l*b/(144*q))) := by
    intro s l hk
    apply one_line projection (s.val ∩ W l) inter_subset_right (a l) (d l) (hw l) hc pal hb hq hk
    intro p
    refine le_trans ?_ (fib p)
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
  obtain ⟨f,h⟩ := existence q b m k (by linarith) hlog hq hm hl count inc
    (fun _ u => prob u) event (fun _ => prob_pos) norm bound
  refine ⟨f,fun S hS => ?_⟩
  exact h ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩⟩
end Fibers
end

noncomputable section
open Finset Real
open scoped Classical
namespace Fibers
variable {F : Type} [Field F] [Fintype F] {b : ℕ}
abbrev Vtx (F : Type) (b : ℕ) := Point F × Fin b
abbrev Hue (b : ℕ) := Fin b ⊕ Fin b
def block (b : ℕ) (l : Line F) := (univ : Finset (Vtx F b)).filter (fun x => On l x.1)

lemma block_size (l : Line F) :
    (block b l).card = Fintype.card F * b := by
  let u : F × Fin b → Vtx F b := fun x =>
    ((x.1,l.2.1+l.1*x.1,l.2.2+l.1^2*x.1),x.2)
  have hi : Function.Injective u := by
    intro x y h
    exact Prod.ext (congrArg (fun v : Vtx F b => v.1.1) h) (congrArg (fun v : Vtx F b => v.2) h)
  have he : block b l = univ.image u := by
    ext x
    simp only [block,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      exact ⟨(x.1.1,x.2),Prod.ext (Prod.ext rfl (Prod.ext h.1.symm h.2.symm)) rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨rfl,rfl⟩
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin]

lemma block_degree (x : Vtx F b) :
    (∑ l : Line F, if x ∈ block b l then (1:ℝ) else 0) = Fintype.card F := by
  let u : F → Line F := fun a =>
    (a,x.1.2.1-a*x.1.1,x.1.2.2-a^2*x.1.1)
  have hi : Function.Injective u := by
    intro a b h
    exact congrArg Prod.fst h
  have he : (univ.filter (fun l => x ∈ block b l)) = univ.image u := by
    ext l
    simp only [mem_filter,mem_univ,true_and,block,mem_image]
    constructor
    · intro h
      exact ⟨l.1,Prod.ext rfl (Prod.ext (sub_eq_of_eq_add h.1) (sub_eq_of_eq_add h.2))⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(sub_add_cancel _ _).symm,(sub_add_cancel _ _).symm⟩
  rw [sum_boole,he,card_image_of_injective _ hi,card_univ]

omit [Field F] in
lemma fiber_size [DecidableEq F] (p : Point F) :
    ((univ : Finset (Vtx F b)).filter (fun x => x.1 = p)).card = b := by
  let u : Fin b → Vtx F b := fun i => (p,i)
  have hi : Function.Injective u := fun _ _ h => congrArg Prod.snd h
  have he : ((univ : Finset (Vtx F b)).filter (fun x => x.1 = p)) = univ.image u := by
    ext ⟨p',i⟩
    simp [u,eq_comm]
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
end Fibers
end

/- Connect the exact sampling experiment to the vertex sets of the
hypergraph. Center labels can be fixed by any rule depending only on the
center set. This is equivalent for the estimate to conditioning on a
choice of the ordering rule in advance. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Fibers
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}

abbrev Board (b : ℕ) (l : Line F) := Pool (block b l) (b^2)
abbrev Sample (F : Type) [Field F] [Fintype F] (b : ℕ) :=
  ∀ l : Line F, Draw (block b l) (b^2) (Hue b)

omit [DecidableEq F] in
def index {l : Line F} (C : Board b l) : ↥C.val ≃ (Fin b × Fin b) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,
        (mem_powersetCard.mp C.property).2,pow_two])

def cell (i : Fin b) {l : Line F} (C : Board b l) (x : Vtx F b) :=
  if h : x ∈ C.val then index C ⟨x,h⟩ else (i,i)

def row (i : Fin b) (l : Line F) (C : Board b l) (x : Vtx F b) : Hue b :=
  Sum.inl (cell i C x).1

def col (i : Fin b) (l : Line F) (C : Board b l) (x : Vtx F b) : Hue b :=
  Sum.inr (cell i C x).2

def localRole (i : Fin b) (l : Line F) (C : Board b l) (g : Vtx F b → Hue b)
    (x : Vtx F b) : Role (Fin b) :=
  if x ∈ C.val then Role.center (cell i C x).1 (cell i C x).2
  else Sum.elim Role.left Role.right (g x)

def grid (i : Fin b) (f : Sample F b) : Data F (Vtx F b) (Fin b) where
  projection := Prod.fst
  c := fun l r s => ((index (f l).1).symm (r,s)).val
  role := fun l => localRole i l (f l).1 (f l).2
  marked := by
    intro l r s
    have hx := ((index (f l).1).symm (r,s)).property
    simp [localRole,cell,hx]

lemma center_eq (i : Fin b) (f : Sample F b) (l : Line F)
    (x : Vtx F b) (hx : x ∈ (f l).1.val) :
    (grid i f).c l (cell i (f l).1 x).1 (cell i (f l).1 x).2 = x := by
  simp [grid,cell,hx]

/-- Any hit delivered by the counting proof is a genuine edge lying
in the prescribed set. The auxiliary coloring outside the line and
at centers has no effect. -/
theorem hit_edge (i : Fin b) (f : Sample F b) (l : Line F)
    (S : Finset (Vtx F b))
    (hit : supplies Prod.fst (S ∩ block b l) (row i l) (col i l) (f l)) :
    ∃ e : Set (Vtx F b), (grid i f).Edge e ∧ e ⊆ ↑S := by
  obtain ⟨x,hx,y,hy,z,hz,cy,cz,xy,yz,zx⟩ := hit
  obtain ⟨hx0,xc⟩ := mem_inter.mp hx
  obtain ⟨hy0,yc⟩ := mem_sdiff.mp hy
  obtain ⟨hz0,zc⟩ := mem_sdiff.mp hz
  obtain ⟨xs,xl⟩ := mem_inter.mp hx0
  obtain ⟨ys,yl⟩ := mem_inter.mp hy0
  obtain ⟨zs,zl⟩ := mem_inter.mp hz0
  refine ⟨{x,y,z},⟨l,?_,?_,?_⟩,?_⟩
  · intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    have all : ∀ v ∈ block b l, On l ((grid i f).projection v) :=
      fun v hv => (mem_filter.mp hv).2
    rcases hu with rfl | rfl | rfl
    · exact all _ xl
    · exact all _ yl
    · exact all _ zl
  · intro u hu v hv hne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    change u.1 ≠ v.1
    grind
  · refine ⟨(cell i (f l).1 x).1,(cell i (f l).1 x).2,y,z,?_,?_,?_⟩
    · simp [grid,localRole,yc,cy,row]
    · simp [grid,localRole,zc,cz,col]
    · rw [center_eq i f l x xc]
  · intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    change u ∈ S
    grind
end Fibers
end

noncomputable section
open Fintype Real
namespace Fibers

/-- A 3-graph whose edges cannot witness a Cooper--Mubayi triangle,
and in which every m-set contains an edge. -/
def Example (V : Type) (m : ℕ) : Prop :=
  ∃ E : Set V → Prop,
    (∀ e, E e → ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ e = {x,y,z}) ∧
    (∀ e f g, E e → E f → E g → ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
       x ∈ e → y ∈ e → y ∈ f → z ∈ f → z ∈ g → x ∈ g →
       ∃ w, w ∈ ({x,y,z} : Set V) ∧ w ∈ e ∧ w ∈ f ∧ w ∈ g) ∧
    (∀ S : Finset V, S.card = m → ∃ e, E e ∧ e ⊆ ↑S)

theorem example_of_grid {F V I : Type} [Field F] (D : Data F V I) (m : ℕ)
    (hits : ∀ S : Finset V, S.card = m → ∃ e, D.Edge e ∧ e ⊆ ↑S) :
    Example V m := by
  refine ⟨D.Edge,?_,?_,hits⟩
  · rintro e ⟨l,_,_,i,j,u,v,hl,hr,he⟩
    refine ⟨D.c l i j,u,v,?_,?_,?_,he⟩
    · intro h
      rw [←h,D.marked] at hl
      contradiction
    · intro h
      rw [h,hr] at hl
      contradiction
    · intro h
      rw [h,D.marked] at hr
      contradiction
  · intro e f g he hf hg x y z xy yz zx xe ye yf zf zg xg
    exact D.common_vertex he hf hg xe ye yf zf zg xg xy yz zx

/-- Finite lower bound. The hypotheses are just a finite field and
the three numerical restrictions on the number of copies. -/
theorem finite_lower (F : Type) [Field F] [Fintype F] (b : ℕ)
    (hb : 8 ≤ b) (hq : 4*b^3 ≤ card F) (hlog : 1024*log (card F) ≤ b) :
    card (Vtx F b) = b*(card F)^3 ∧ Example (Vtx F b) (16*b*(card F)^2) := by
  classical
  have lv : card (Line F) = (card F)^3 := by
    simp only [Line,card_prod]; ring
  have size : card (Vtx F b) = b*(card F)^3 := by
    simp only [Vtx,Point,card_prod,Fintype.card_fin]; ring
  have B : 8 ≤ (b:ℝ) := by exact_mod_cast hb
  have Q : 4*(b:ℝ)^3 ≤ card F := by exact_mod_cast hq
  have cnt : (card (Hue b):ℝ) = 2*b := by
    simp [Hue,two_mul]
  have W : ∀ l : Line F, ((block b l).card:ℝ) = (card F:ℝ)*b := by
    intro l
    rw [block_size]
    push_cast
    rfl
  let i : Fin b := ⟨0,by omega⟩
  obtain ⟨f,hit⟩ := all_sets (V := Vtx F b) (P := Point F) (m := 16*b*(card F)^2)
    Prod.fst (block b) (row i) (col i) B Q hlog (by push_cast; rfl)
    (by push_cast; rfl) (by exact_mod_cast size) (by exact_mod_cast lv) cnt W
    block_degree (fun p => by rw [fiber_size])
  refine ⟨size, example_of_grid (grid i f) _ ?_⟩
  intro S hS
  obtain ⟨l,he⟩ := hit S hS
  exact hit_edge i f l S he
end Fibers
end

noncomputable section
open Real
namespace Fibers

lemma fourth {t : ℝ} (ht : 0 < t) (hl : 0 ≤ log t) : (log t)^4 ≤ 24*t := by
  have h := pow_div_factorial_le_exp (log t) hl 4
  rw [exp_log ht] at h
  norm_num [Nat.factorial] at h
  linarith

/-- One explicit large threshold, chosen only to simplify estimates. -/
lemma root_bounds {t : ℝ} (ht : 0 < t) (hL : 10^13 ≤ log t) :
    let u := √(t/log t)/512
    1 ≤ u ∧ t ≤ u^4 ∧ 2*u ≤ t := by
  have tp : 1 < t := by linarith [log_le_sub_one_of_pos ht]
  have lp : 1 ≤ log t := by linarith
  have lpos : 0 < log t := by linarith
  have h0 : 24*512^4 ≤ (log t)^2 := by nlinarith
  have h1 : 512^4*(log t)^2 ≤ t := by
    linarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg (log t)),fourth ht lpos.le]
  let u := √(t/log t)/512
  have u0 : 0 ≤ u := by unfold u; positivity
  have hu : u^2 = t/(512^2 * log t) := by
    unfold u
    rw [div_pow,sq_sqrt (by positivity : 0 ≤ t/log t)]
    ring
  have hu4 : t ≤ u^4 := by
    rw [show u^4 = (u^2)^2 by ring,hu]
    field_simp
    linarith only [h1]
  have hu1 : 1 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1) u0 (by decide : 4 ≠ 0)).mp
    rw [one_pow]
    exact tp.le.trans hu4
  have hu2 : 2*u ≤ t := by
    have h : 2*u^2 ≤ t := by
      rw [hu,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 512^2 * log t)]
      nlinarith
    nlinarith
  exact ⟨hu1,hu4,hu2⟩

lemma pick_prime {t : ℝ} (ht : 0 < t) (hL : 10^13 ≤ log t) :
    let u := √(t/log t)/512
    ∃ q : ℕ, q.Prime ∧ u < q ∧ (q:ℝ) ≤ 2*u ∧
      log t / 4 ≤ log q ∧ log q ≤ log t := by
  let u := √(t/log t)/512
  obtain ⟨hu1,hu4,hu2⟩ := root_bounds ht hL
  change 1 ≤ u at hu1
  change t ≤ u^4 at hu4
  change 2*u ≤ t at hu2
  have pos : (1:ℕ) ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu1)
  obtain ⟨q,prime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊u⌋₊ (by omega)
  have hq1 : u < (q:ℝ) := by
    have h : (⌊u⌋₊:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hlo
    exact (Nat.lt_floor_add_one u).trans_le h
  have hq2 : (q:ℝ) ≤ 2*u := by
    have h : (q:ℝ) ≤ 2*⌊u⌋₊ := by exact_mod_cast hhi
    linarith [Nat.floor_le (show 0 ≤ u by linarith)]
  have hq3 : log t ≤ log ((q:ℝ)^4) :=
    log_le_log ht (hu4.trans (pow_le_pow_left₀ (by linarith) hq1.le 4))
  rw [Real.log_pow] at hq3
  norm_num at hq3
  exact ⟨q,prime,hq1,hq2,by linarith,log_le_log (by linarith) (hq2.trans hu2)⟩

lemma copies {t : ℝ} {q : ℕ} (qp : 0 < (q:ℝ)) (hL : 10^13 ≤ log t)
    (hlo : log t / 4 ≤ log q) (hhi : log q ≤ log t) :
    ∃ b : ℕ, 8 ≤ b ∧ 4*b^3 ≤ q ∧ 1024*log q ≤ b ∧
      256*log t ≤ b ∧ (b:ℝ) ≤ 1025*log t := by
  let b := ⌈1024*log q⌉₊
  have lp : 0 ≤ log q := by linarith
  have low : 1024*log q ≤ b := Nat.le_ceil _
  have up : (b:ℝ) ≤ 1025*log q := by
    have h : (b:ℝ) < 1024*log q + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have size : (4:ℝ)*b^3 ≤ q := by
    have t1 : (4:ℝ)*1025^3*24 ≤ log q := by linarith
    have t2 := mul_le_mul_of_nonneg_right t1 (pow_nonneg lp 3)
    have t3 := pow_le_pow_left₀ (Nat.cast_nonneg b) up 3
    linarith only [t2,t3,fourth qp lp]
  have h8 : (8:ℝ) ≤ b := by linarith
  exact ⟨b,by exact_mod_cast h8,by exact_mod_cast size,low,by linarith,by linarith⟩
end Fibers
end

/- Theorem 5.1 for all sufficiently large t, stated for the exact
constant 2^(-19) using t * sqrt t for the power t^(3/2). -/
noncomputable section
open Real Fintype
namespace Fibers

lemma scale {t q b : ℝ} (ht : 0 < t) (hl : 0 < log t)
    (lo : √(t/log t)/512 < q) (hi : q ≤ 2*(√(t/log t)/512))
    (bl : 256*log t ≤ b) (bu : b ≤ 1025*log t) :
    16*b*q^2 < t ∧ (1/2^19)*(t*√t/√(log t)) ≤ b*q^3 := by
  let u := √(t/log t)/512
  change u < q at lo
  change q ≤ 2*u at hi
  have un : 0 ≤ u := by unfold u; positivity
  have bp : 0 < b := by linarith
  have qp : 0 < q := by linarith
  have hu : u^2 = t/(512^2 * log t) := by
    unfold u
    rw [div_pow,sq_sqrt (by positivity : 0 ≤ t/log t)]
    ring
  constructor
  · calc
      _ ≤ 16*(1025*log t)*(2*u)^2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ qp.le hi 2) (by positivity) (by positivity)
      _ < t := by rw [mul_pow,hu]; field_simp; linarith
  · calc
      _ = 256*log t * u^3 := by
        rw [pow_succ u 2,hu]
        unfold u
        rw [sqrt_div ht.le]
        field_simp
        ring
      _ ≤ b*q^3 := mul_le_mul bl (pow_le_pow_left₀ un lo.le 3) (by positivity) bp.le

lemma increase {V : Type} {m t : ℕ} (ex : Example V m) (h : m ≤ t) :
    Example V t := by
  obtain ⟨E,hu,hfree,hits⟩ := ex
  refine ⟨E,hu,hfree,?_⟩
  intro S hs
  obtain ⟨A,sub,ha⟩ := Finset.exists_subset_card_eq (h.trans_eq hs.symm)
  obtain ⟨e,he,heA⟩ := hits A ha
  exact ⟨e,he,fun _ hx => sub (heA hx)⟩

/-- Explicit sufficiently-large condition for the construction. -/
theorem lower_for (t : ℕ) (ht : 0 < (t:ℝ)) (hL : 10^13 ≤ log t) :
    ∃ (V : Type) (_ : Fintype V),
       (1/2^19:ℝ)*((t:ℝ)*√t/√(log t)) ≤ card V ∧ Example V t := by
  obtain ⟨q,prime,lo,hi,lq,uq⟩ := pick_prime ht hL
  have qp : (0:ℝ) < q := by exact_mod_cast prime.pos
  obtain ⟨b,hb,hq,hlog,bl,bu⟩ := copies qp hL lq uq
  obtain ⟨small,large⟩ := scale ht (by linarith) lo hi bl bu
  let : Fact q.Prime := ⟨prime⟩
  have e := finite_lower (ZMod q) b hb (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [ZMod.card] at e
  refine ⟨Vtx (ZMod q) b,inferInstance,?_,increase e.2 ?_⟩
  · rw [e.1]
    exact_mod_cast large
  · exact_mod_cast small.le

/-- Theorem 5.1 with c = 1 / 2^19. Example contains the edge size,
triangle exclusion and independent set assertions. -/
theorem lower_bound :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V),
        (1/2^19:ℝ)*((t:ℝ)*√t/√(log t)) ≤ card V ∧ Example V t := by
  refine ⟨⌈exp (10^13)⌉₊,?_⟩
  intro t h
  have h' : exp (10^13) ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have hL := log_le_log (exp_pos _) h'
  rw [log_exp] at hL
  exact lower_for t ((exp_pos _).trans_le h') hL
end Fibers
end
