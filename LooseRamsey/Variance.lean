module

public import LooseRamsey.Arrangement

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Directions

/- Real-variable proof of the line variance inequality. The averages
in any three distinct directions send a mean-zero function to zero. -/
variable {F : Type} [Field F] [Fintype F]
def shift (a t : F) (x : Point F) : Point F :=
  (x.1+t,x.2.1+a*t,x.2.2+a^2*t)
def site (l : Line F) (t : F) : Point F :=
  (t,l.2.1+l.1*t,l.2.2+l.1^2*t)
def through (a : F) (x : Point F) : Line F :=
  (a,x.2.1-a*x.1,x.2.2-a^2*x.1)

lemma site_on (l : Line F) (t : F) : On l (site l t) := ⟨rfl,rfl⟩
lemma site_of_on {l : Line F} {x : Point F} (hx : On l x) : site l x.1 = x :=
  Prod.ext rfl (Prod.ext hx.1.symm hx.2.symm)

lemma unshift (a t : F) (x : Point F) : shift a (-t) (shift a t x) = x := by
  simp [shift]
lemma commute (a b t u : F) (x : Point F) :
    shift a t (shift b u x) = shift b u (shift a t x) := by
  simp only [shift]; exact Prod.ext (by dsimp;ring) (Prod.ext (by dsimp;ring) (by dsimp;ring))

lemma sweep (a b c : F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : Point F) :
    Function.Bijective (fun y : Point F => shift c y.2.2 (shift b y.2.1 (shift a y.1 x))) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
  simp only [shift,Prod.mk.injEq] at h
  obtain ⟨h0,h1,h2⟩ := h
  have eq : (a-b)*(a-c)*(u-u') = 0 := by
    linear_combination b*c*h0 - (b+c)*h1 + h2
  have eu := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)))
  subst u'
  have ev : (b-c)*(v-v') = 0 := by linear_combination h1 - c*h0
  have v0 := sub_eq_zero.mp ((mul_eq_zero.mp ev).resolve_left (sub_ne_zero.mpr bc))
  subst v'
  exact Prod.ext rfl (Prod.ext rfl (add_left_cancel h0))

abbrev qR (F : Type) [Fintype F] := (Fintype.card F : ℝ)
def P (a : F) (f : Point F → ℝ) (x : Point F) : ℝ :=
  (qR F)⁻¹ * ∑ t, f (shift a t x)
def dot (f g : Point F → ℝ) := ∑ x, f x * g x
lemma dcomm (f g : Point F → ℝ) : dot f g = dot g f := by
  unfold dot; simp only [mul_comm]

lemma pc (a b : F) (f : Point F → ℝ) : P a (P b f) = P b (P a f) := by
  funext x
  simp only [P,←mul_sum]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg f (commute ..)
lemma pfix (a : F) (f : Point F → ℝ) (x : Point F) (u : F) :
    P a f (shift a u x) = P a f x := by
  unfold P
  congr 1
  apply Fintype.sum_bijective (fun t => u+t) (Equiv.addLeft u).bijective
  intro t
  simp [shift,mul_add,add_assoc]
lemma idem (a : F) (f : Point F → ℝ) : P a (P a f) = P a f := by
  funext x
  have hp : 0 < qR F := by unfold qR; positivity
  rw [P]
  simp only [pfix,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hp.ne' _
lemma adj (a : F) (f g : Point F → ℝ) : dot (P a f) g = dot f (P a g) := by
  simp only [dot,P,mul_assoc,sum_mul]
  conv_rhs => arg 2; ext x; rw [mul_left_comm]
  simp only [←mul_sum]
  rw [sum_comm]
  conv_rhs => arg 2; enter [2,x]; rw [mul_sum]
  conv_rhs => rw [sum_comm]
  congr 1
  apply Fintype.sum_bijective (fun t : F => -t) (Equiv.neg F).bijective
  intro t
  apply Fintype.sum_bijective (shift a t) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (g:=shift a (-t)) (unshift a t)))
  intro x
  rw [unshift]
lemma self (a : F) (f : Point F → ℝ) : dot (P a f) (P a f) = dot f (P a f) := by
  rw [adj,idem]
lemma vanish (f : Point F → ℝ) (zero : ∑ x, f x = 0)
    {a b c : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    P a (P b (P c f)) = fun _ => 0 := by
  funext x
  have eq := Fintype.sum_bijective _ (sweep a b c ab ac bc x)
    (fun y : Point F => f (shift c y.2.2 (shift b y.2.1 (shift a y.1 x)))) f (fun _ => rfl)
  rw [zero,Fintype.sum_prod_type] at eq
  simp_rw [Fintype.sum_prod_type] at eq
  simp only [P,←mul_sum,eq,mul_zero]


def together (s : Finset F) (u : F → Point F → ℝ) (x : Point F) := ∑ a ∈ s, u a x
lemma dot_sum (s : Finset F) (f : Point F → ℝ) (u : F → Point F → ℝ) :
    dot f (together s u) = ∑ a ∈ s, dot f (u a) := by
  simp only [dot,together,mul_sum];rw [sum_comm]
lemma gram (s : Finset F) (u : F → Point F → ℝ) :
    dot (together s u) (together s u) = ∑ a ∈ s, ∑ b ∈ s, dot (u a) (u b) := by
  rw [dot_sum]
  exact sum_congr rfl fun a _ => (dcomm _ _).trans (dot_sum ..)
lemma energy (f g : Point F → ℝ) (t : ℝ) :
    2*t*dot f g ≤ t^2*dot f f + dot g g := by
  unfold dot
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (t*f x-g x)]

lemma plane (f : Point F → ℝ) (zero : ∑ x, f x = 0) (a : F) :
    ∑ b, dot (P a f) (P b f) ≤ 2 * dot (P a f) (P a f) := by
  let s := univ.erase a
  let u (b : F) := P b (P a f)
  have off (b : F) (hb : b ∈ s) (c : F) (hc : c ∈ s) (ne : c ≠ b) :
      dot (u b) (u c) = 0 := by
    unfold u
    rw [adj b,vanish f zero ne.symm (mem_erase.mp hb).1 (mem_erase.mp hc).1]
    simp [dot]
  have eq : dot (together s u) (together s u) = dot (P a f) (together s u) := by
    rw [gram,dot_sum]
    apply sum_congr rfl
    intro b hb
    rw [sum_eq_single_of_mem b hb (off b hb)]
    exact self _ _
  have eq' (b : F) : dot (P a f) (P b f) = dot (P a f) (u b) := by
    unfold u
    rw [pc b a,←adj a (P a f),idem]
  have h := energy (P a f) (together s u) 1
  rw [eq,dot_sum] at h
  rw [←sum_erase_add _ _ (mem_univ a)]
  change ∑ b ∈ s, dot (P a f) (P b f) + _ ≤ _
  rw [sum_congr rfl fun b (_ : b ∈ s) => eq' b]
  linarith

theorem proj_bound (f : Point F → ℝ) (zero : ∑ x, f x = 0) :
    ∑ a, dot (P a f) (P a f) ≤ 2 * dot f f := by
  let u (a : F) := P a f
  have h := energy f (together univ u) 2
  rw [gram, dot_sum] at h
  have h' := sum_le_sum (s:=univ) fun a _ => plane f zero a
  rw [←mul_sum] at h'
  unfold u at h
  have eq : ∑ a, dot f (P a f) = ∑ a, dot (P a f) (P a f) :=
    sum_congr rfl fun a _ => (self a f).symm
  rw [eq] at h
  linarith


def along (l : Line F) (f : Point F → ℝ) := ∑ t, f (site l t)
lemma line_avg (a : F) (f : Point F → ℝ) (x : Point F) :
    P a f x = (qR F)⁻¹ * along (through a x) f := by
  unfold P along
  congr 1
  apply Fintype.sum_bijective (fun t => x.1+t) (Equiv.addLeft x.1).bijective
  intro t
  congr 1
  exact Prod.ext rfl (Prod.ext (by simp [shift,site,through,mul_add];ring)
    (by simp [shift,site,through,mul_add];ring))

lemma each (a : F) (f : Point F → ℝ) :
    ∑ u : F × F, (along (a,u) f)^2 = qR F * dot (P a f) (P a f) := by
  let e (x : Point F) := site (a,x.2) x.1
  have bij : Function.Bijective e := by
    apply Finite.injective_iff_bijective.mp
    intro x y he
    have inv (w : Point F) : ((e w).1,(through a (e w)).2) = w := by simp [e,through,site]
    rw [←inv x,he,inv]
  have eq := Fintype.sum_bijective _ bij (fun x => P a f (e x) * P a f (e x))
    (fun x => P a f x * P a f x) (fun _ => rfl)
  unfold dot
  rw [←eq]
  conv_rhs => rw [Fintype.sum_prod_type]
  have inv (t : F) (u : F × F) : P a f (e (t,u)) = (qR F)⁻¹ * along (a,u) f := by
    rw [line_avg];simp [e,site,through]
  have p : 0 < qR F := by unfold qR; positivity
  simp only [inv,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  change _ = qR F * (qR F * _)
  field_simp

lemma line_var {f : Point F → ℝ} {K m : ℝ} (nn : ∀ x, 0 ≤ f x)
    (bd : ∀ x, f x ≤ K) (mass : ∑ x, f x = m) :
    ∑ l : Line F, (along l f - m / qR F ^ 2)^2 ≤ 2 * qR F * K * m := by
  let t := m / qR F ^ 3
  let g (x : Point F) := f x - t
  have hq : 0 < qR F := by unfold qR; positivity
  have count : (Fintype.card (Point F) : ℝ) = qR F ^ 3 := by
    simp [Point,qR];ring
  have zero : ∑ x, g x = 0 := by
    simp only [g,sum_sub_distrib,mass,sum_const,card_univ,nsmul_eq_mul,count,t]
    field_simp
    ring
  have d : dot g g ≤ K*m := by
    have e : dot g g = dot f g := by
      unfold dot
      conv_lhs => arg 2; ext x; lhs; unfold g
      simp only [sub_mul,sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero]
    rw [e]
    have tp : 0 ≤ t := by unfold t;rw [←mass];exact div_nonneg (sum_nonneg fun x _ => nn x) (by positivity)
    rw [←mass,mul_sum]
    apply sum_le_sum
    intro x _
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_left (bd x) (nn x),mul_nonneg (nn x) tp]
  have l (x : Line F) : along x f - m / qR F ^ 2 = along x g := by
    simp only [g,along,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,t]
    congr 1
    change _ = qR F * _
    field_simp
  simp_rw [l]
  rw [Fintype.sum_prod_type]
  simp_rw [each,←mul_sum]
  exact (mul_le_mul_of_nonneg_left ((proj_bound g zero).trans
    (mul_le_mul_of_nonneg_left d (by norm_num))) hq.le).trans (le_of_eq (by ring))

variable {V : Type} [DecidableEq V]
def onLine (proj : V → Point F) (S : Finset V) (l : Line F) :=
  S.filter fun v => On l (proj v)
theorem var_set (proj : V → Point F) (S : Finset V) (K : ℕ)
    (bd : ∀ p, (S.filter fun v => proj v = p).card ≤ K) :
    ∑ l, ((onLine proj S l).card - (S.card:ℝ) / qR F ^ 2)^2 ≤
      2 * qR F * K * S.card := by
  let f (x : Point F) := ((S.filter fun v => proj v = x).card:ℝ)
  have mass : ∑ x, f x = (S.card:ℝ) := by
    unfold f
    rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    simp
  have eq (l : Line F) : ((onLine proj S l).card:ℝ) = along l f := by
    let A := univ.image (site l)
    have he : onLine proj S l = S.filter fun x => proj x ∈ A := by
      ext x
      simp only [onLine,A,mem_filter,mem_image,mem_univ,true_and]
      apply and_congr_right
      intro _
      exact ⟨fun h => ⟨_,site_of_on h⟩,by rintro ⟨t,h⟩; rw [←h];exact site_on _ _⟩
    rw [he,←sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
    unfold A
    rw [sum_image (by intro x _ y _ e;exact congrArg Prod.fst e)]
    rfl
  simp_rw [eq]
  exact line_var (fun _ => Nat.cast_nonneg _) (fun x => Nat.cast_le.mpr (bd x)) mass
end Directions
