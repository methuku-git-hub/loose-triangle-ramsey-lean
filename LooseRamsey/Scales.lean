module

public import LooseRamsey.Construction

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

/- Parameter selection for every sufficiently large integer t.
All powers used in choosing a side length are natural powers. -/
variable {s r d t : ℕ}

lemma pick_side (pr : 0 < r) (J C N b : ℕ) (hb : 0 < b) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 1 < (t:ℝ) ∧ ∃ s : ℕ,
      J < s ∧ (128*(r:ℝ))*log t ≤ (s:ℝ)^b ∧ (s:ℝ)^b ≤ (2:ℝ)^b * (128*(r:ℝ)) * log t ∧ C*s^N ≤ t := by
  let z := (C:ℝ)*(256*(r:ℝ))^N*((N+1).factorial:ℝ) + (J:ℝ)^b + 1
  refine ⟨⌈exp z⌉₊,?_⟩
  intro t ht
  have et : exp z ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have lt : z ≤ log t := by simpa using log_le_log (exp_pos z) et
  have ht1 : 1 < (t:ℝ) := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by unfold z; positivity)) et
  have pos := log_pos ht1
  have ltlog := le_mul_of_one_le_left pos.le (show (1:ℝ) ≤ r by exact_mod_cast pr)
  have bz : (J:ℝ)^b < (128*(r:ℝ))*log t := by
    unfold z at lt
    linarith [show 0 ≤ (C:ℝ)*(256*(r:ℝ))^N*((N+1).factorial:ℝ) by positivity]
  have lj : (1:ℝ) ≤ log t := by
    unfold z at lt
    linarith [show 0 ≤ (C:ℝ)*(256*(r:ℝ))^N*((N+1).factorial:ℝ) + (J:ℝ)^b by positivity]
  have enough : ∃ s : ℕ, (128*(r:ℝ))*log t ≤ (s:ℝ)^b := by
    refine ⟨⌈(128*(r:ℝ))*log t⌉₊,(Nat.le_ceil _).trans ?_⟩
    exact_mod_cast Nat.le_self_pow hb.ne' ⌈(128*(r:ℝ))*log t⌉₊
  let s := Nat.find enough
  have low : (128*(r:ℝ))*log t ≤ (s:ℝ)^b := Nat.find_spec enough
  have large : J < s := by
    by_contra! no
    exact (bz.trans_le low).not_ge (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr no) b)
  have gt : 1 < s := by
    by_contra! le
    have k := low.trans (pow_le_pow_left₀ (by positivity) (show (s:ℝ) ≤ 1 by exact_mod_cast le) b)
    rw [one_pow] at k
    linarith
  have prev : ((s-1:ℕ):ℝ)^b < (128*(r:ℝ)) * log t :=
    lt_of_not_ge (Nat.find_min enough (show s-1 < s by omega))
  have cover : (s:ℝ) ≤ 2*((s-1:ℕ):ℝ) := by exact_mod_cast (show s ≤ 2*(s-1) by omega)
  refine ⟨ht1,s,large,low,?_,?_⟩
  · apply (pow_le_pow_left₀ (by positivity) cover b).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left prev.le (by positivity)
  · have v : (s:ℝ) ≤ (256*(r:ℝ))*log t := by
      have pr : ((s-1:ℕ):ℝ) ≤ ((s-1:ℕ):ℝ)^b :=
        by exact_mod_cast Nat.le_self_pow hb.ne' (s-1)
      linarith
    have u := pow_div_factorial_le_exp (log t) pos.le (N+1)
    rw [exp_log (by linarith : (0:ℝ)<t),pow_succ] at u
    have lhs : (C:ℝ)*(256*(r:ℝ))^N*((N+1).factorial:ℝ) ≤ log t := by
      unfold z at lt;linarith [show 0 ≤ (J:ℝ)^b by positivity]
    have m : (C:ℝ)*(s:ℝ)^N ≤ t := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v N)
        (Nat.cast_nonneg C)).trans
      apply le_trans _ u
      rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (N+1) : (0:ℝ) < (N+1).factorial),mul_pow]
      apply le_trans _ (mul_le_mul_of_nonneg_left lhs (by positivity : 0 ≤ (log t)^N))
      exact le_of_eq (by ring)
    exact_mod_cast m

theorem prime_scale (B P t : ℕ) (bp : 0 < B) (pp : 0 < P)
    (large : 128*B*P^2 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ P ≤ q ∧ 16*B*q^2 ≤ t ∧ t ≤ 8*(16*B*q^2) := by
  have br : (0:ℝ)<B := by exact_mod_cast bp
  have pr : (1:ℝ)≤P := by exact_mod_cast pp
  let x := √((t:ℝ)/(128*B))
  have lo : (P:ℝ) ≤ x := by
    unfold x
    rw [le_sqrt (by positivity) (by positivity),le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast large
  have pos : (1:ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using pr.trans lo)
  obtain ⟨q,prime,hq,uq⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  have lq : x < (q:ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hq)
  have h : (q:ℝ) ≤ 2*x := by
    have h : (q:ℝ) ≤ 2*⌊x⌋₊ := by exact_mod_cast uq
    linarith [Nat.floor_le (show 0 ≤ x by positivity)]
  have sq : x^2 = (t:ℝ)/(128*B) := sq_sqrt (by positivity)
  refine ⟨q,prime,by exact_mod_cast (lo.trans lq.le),?_,?_⟩
  · have k : 16*(B:ℝ)*q^2 ≤ (t:ℝ) := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)).trans
      rw [mul_pow,sq];field_simp;linarith
    exact_mod_cast k
  · have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) lq.le 2
    rw [sq,div_le_iff₀ (by positivity)] at k
    have k' : (t:ℝ) ≤ 8*(16*(B:ℝ)*q^2) := by linarith
    exact_mod_cast k'


def coeff (r d : ℕ) : ℝ :=
  √(1/((8:ℝ)^3 * (16*r*mult r d)^3 * (2^(2*d-4)*(128*(r:ℝ)))))

lemma ratio {q : ℕ} (pr : 0 < r) (ps : 0 < s) (lt : 1 < (t:ℝ))
    (upper : (pop s d:ℝ) / (s^4:ℕ) ≤ 2^(2*d-4)*(128*(r:ℝ))*log t)
    (rel : t ≤ 8*target s d r q) :
    coeff r d * ((t:ℝ)*√t / √(log t)) ≤ vertices s d q := by
  let m := (target s d r q:ℝ)
  let n := (vertices s d q:ℝ)
  let D := (pop s d:ℝ)
  let h := ((s^4:ℕ):ℝ)
  let C := (mult r d:ℝ)
  let a := (2:ℝ)^(2*d-4)*(128*(r:ℝ))
  have lp : 0 < log t := log_pos lt
  have cp : 0 < C := by unfold C mult cost; positivity
  have dp : 0 < D := by unfold D pop; positivity
  have hp : 0 < h := by unfold h; positivity
  have ap : 0 < a := by unfold a; positivity
  have eq : n^2*(16*r*C)^3*D = m^3*h := by
    apply scaling D h C r q (bound s d r) (pop s d * (s^4)^2:ℕ) n m
    · unfold C D h bound;push_cast;rfl
    · unfold D h;push_cast;rfl
    · unfold n vertices;push_cast;rfl
    · unfold m target;push_cast;rfl
  have b : D/h ≤ a * log t := upper
  have k : m^3 ≤ n^2*(16*r*C)^3*(a*log t) := by
    apply (le_trans _ (mul_le_mul_of_nonneg_left b (by positivity)))
    rw [←mul_div_assoc,eq,mul_div_cancel_right₀ _ hp.ne']
  have y : (t:ℝ)^3 ≤ 8^3*(n^2*(16*r*C)^3*(a*log t)) := by
    have l : (t:ℝ) ≤ 8*m := by unfold m;exact_mod_cast rel
    apply (pow_le_pow_left₀ (by positivity) l 3).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left k (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  change (√(1/((8:ℝ)^3*(16*r*C)^3*a)) * ((t:ℝ)*√t/√(log t)))^2 ≤ n^2
  rw [mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow (t:ℝ) (√t),Real.sq_sqrt (by positivity),
    Real.sq_sqrt lp.le]
  rw [div_mul_div_comm,one_mul,div_le_iff₀ (by positivity)]
  linarith only [y]

def pad (s d r : ℕ) := (16*r*mult r d+2)*s^(6*d+8)
def panel (r d : ℕ) := 128*r*mult r d*(16*r*mult r d+2)^2
lemma big_pad (ps : 0 < s) :
    2*(number s d * (8*r*bound s d r)+1) ≤ pad s d r := by
  have eq : 2 * (number s d * (8*r*bound s d r)+1) =
      (16*r*mult r d)*s^(6*d+8)+2 := by
    unfold number bound pop
    rw [pow_add,pow_mul',show s^8=(s^4)^2 by ring]
    ring
  rw [eq,pad,add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (by positivity)) _
lemma pad_sq :
    128*(r*bound s d r)*(pad s d r)^2 = panel r d * s^(14*d+20) := by
  unfold bound pad panel pop
  rw [show 14*d+20 = (2*d+4) + (6*d+8)*2 by omega,pow_add s (2*d+4),pow_mul s (6*d+8),
    pow_add s (2*d),pow_mul' s 2]
  ring
lemma enough_points {q : ℕ} (ps : 0 < s) (pr : 0 < r)
    (lo : pad s d r ≤ q) (fit : target s d r q ≤ t) :
    vertices s d q ≤ t^2 := by
  have a : pop s d * (s^4)^2 ≤ q := by
    apply le_trans _ lo
    unfold pad pop
    rw [←pow_mul,←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right ps (by omega : d*2+4*2 ≤ 6*d+8)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have b : q^2 ≤ t :=
    le_trans (Nat.le_mul_of_pos_left _ (by unfold bound mult pop cost;positivity :
      0 < 16*r*bound s d r)) fit
  exact (Nat.mul_le_mul_right (q^3) a).trans ((le_of_eq (by ring : q*q^3=(q^2)^2)).trans
    (Nat.pow_le_pow_left b 2))

theorem all_r (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
        c * ((t:ℝ) * √t / √(log t)) ≤ Fintype.card V ∧
        ∃ H : LooseRamsey.Family V, (∀ e ∈ H, e.card = r) ∧ LooseRamsey.Free H ∧
          ∀ S : Finset V, S.card = t → ¬ LooseRamsey.Indept H S := by
  let d := dim r
  have pr : 0 < r := by omega
  have dd : 2 < d := by unfold d dim;omega
  obtain ⟨t₀,f⟩ := pick_side pr (r+limitSide r d) (panel r d) (14*d+20) (2*d-4) (by omega)
  refine ⟨coeff r d,by unfold coeff mult cost; positivity,t₀,?_⟩
  intro t ht
  obtain ⟨lt,s,large,lower,upper,g⟩ := f t ht
  have rs := lt_of_le_of_lt (Nat.le_add_right _ _) large
  have ps := pr.trans rs
  have h : (pop s d:ℝ) / (s^4:ℕ) = (s:ℝ)^(2*d-4) := by
    rw [div_eq_iff (by positivity : ((s^4:ℕ):ℝ) ≠ 0)]
    unfold pop;push_cast
    rw [←pow_add, Nat.sub_add_cancel (by omega),mul_comm 2 d,pow_mul (s:ℝ) d 2]
  obtain ⟨A⟩ := internal hr ps (show d=dim r from rfl) ((Nat.le_add_left _ _).trans_lt large)
  rw [←pad_sq] at g
  obtain ⟨q,prime,lq,uq,tq⟩ := prime_scale (r*bound s d r) (pad s d r) t
    (by unfold bound mult pop cost;positivity) (by unfold pad;positivity) g
  rw [←mul_assoc 16] at uq tq
  let : Fact q.Prime := ⟨prime⟩
  have h₁ : 128*r*log t ≤ (pop s d:ℝ)/(s^4:ℕ) := h.symm ▸ lower
  have h₂ : (pop s d:ℝ)/(s^4:ℕ) ≤ 2^(2*d-4)*(128*(r:ℝ))*log t := h.symm ▸ upper
  have a := finite (ZMod q) hr ps A t lt h₁ (by rw [ZMod.card];exact (big_pad ps).trans lq)
    (by rw [ZMod.card];exact enough_points ps pr lq uq) (by rw [ZMod.card];exact uq)
  let dec (F : Type) : DecidableEq (Vert F s d) := inferInstance
  refine ⟨Vert (ZMod q) s d,inferInstance,dec (ZMod q),?_,a⟩
  rw [cardV,ZMod.card]
  exact ratio pr ps lt h₂ (by rw [target];omega)
end Higher
