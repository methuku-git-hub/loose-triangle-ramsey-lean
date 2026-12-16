module

public import LooseRamsey.Selection

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# The upper bounds for independent sets and Ramsey numbers
-/

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
lemma logroom {n u b D : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (big : 1024/b^3 ≤ D) (size : D*u^3 ≤ n^2*log n) :
    8*u/n ≤ b ∧ log n ≤ 6 * log (b/(8*u/n)) := by
  have np : 0 < n := by linarith
  have root : 0 < √n := sqrt_pos.mpr np
  have bound := (mul_le_mul_of_nonneg_right big (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left (logsmall np) (sq_nonneg n)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at bound
  have step : √n ≤ (b/(8*u/n))^3 := by
    rw [div_div_eq_mul_div,div_pow,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ root
    calc
      _ = n * (8*u)^3 := by rw [mul_right_comm,← sq,sq_sqrt np.le]
      _ ≤ (b*n)^3 * √n := by linarith only [mul_le_mul_of_nonneg_left bound np.le]
  have sr := log_le_log root step
  rw [log_sqrt np.le,log_pow] at sr
  norm_num at sr
  have pl : log n ≤ 6*log (b/(8*u/n)) := by linarith
  have one : 1 < b/(8*u/n) := by
    by_contra! small
    linarith [log_pos hn,log_nonpos (by positivity) small]
  exact ⟨((one_lt_div (by positivity)).mp one).le,pl⟩

lemma scale_contra {n u b D M k : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (hm : 0 < M) (hk : 0 < k) (big : 1024/b^3 ≤ D) (large : 10000*k*M ≤ D)
    (size : D*u^3 ≤ n^2*log n)
    (core : ∀ p : ℝ, 0 < p → p ≤ b → 0 < log (b/p) →
      n*p - M/log (b/p)*(n*(3*u*k)*p^3 + n*(n*k)*p^4) ≤ 4*u) : False := by
  have np : 0 < n := by linarith
  let p := 8*u/n
  let L := log (b/p)
  obtain ⟨pb,ll⟩ := logroom hn hu hb big size
  have lp : 0 < L := by unfold L p; linarith [log_pos hn]
  have h := core p (by unfold p; positivity) pb lp
  have st : n*p = 8*u := by unfold p; field_simp
  have en : n*(3*u*k)*p^3 + n*(n*k)*p^4 = 5632*k*u^4/n^2 := by
    unfold p; field_simp; ring
  rw [st,en] at h
  have h' : 4*u ≤ M/L * (5632*k*u^4/n^2) := by unfold L; linarith only [h]
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)] at h'
  have cost := (mul_le_mul_of_nonneg_right large (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left ll (sq_nonneg n)))
  change 10000*k*M*u^3 ≤ n^2*(6*L) at cost
  linarith only [h',mul_le_mul_of_nonneg_right cost hu.le,
    show 0 < k*M*u^4 by positivity]
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
variable {H : Family V}

lemma maxInd (H : Family V) : (∃ I : Finset V, Indept H I) →
    ∃ I : Finset V, Indept H I ∧ Bounded H I.card := by
  rintro ⟨J,hJ⟩
  let F := univ.filter (Indept H)
  obtain ⟨I,hi,opt⟩ := exists_max_image F Finset.card ⟨J,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  exact ⟨I,(mem_filter.mp hi).2,fun S hs => opt S (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩

lemma sing (ra : Rank H r) (x : V) : Indept H {x} := by
  intro e he eq
  have k := card_le_card eq
  rw [card_singleton] at k
  have := (ra e he).1
  omega

/-- The independence bound in cubed form, valid also for mixed ranks. -/
theorem cubic (r : ℕ) (r3 : 3 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
    1 < Fintype.card V → Rank H r → Free H →
    ∃ I : Finset V, Indept H I ∧
      (Fintype.card V:ℝ)^2 * log (Fintype.card V) < D * (I.card:ℝ)^3 := by
  let K := boundK r
  have k1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr k1
  obtain ⟨b,M,co⟩ := costs r3 k1
  have bp := co.bp
  have mp := co.mp
  let D := 1024/b^3 + 10000*K*M
  refine ⟨D,by unfold D; positivity,?_⟩
  intro W fw dw G size ra fr
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨I,ind,bd⟩ := maxInd G ⟨_,sing ra x⟩
  refine ⟨I,ind,?_⟩
  by_contra! bad
  have ni : 1 ≤ I.card := by simpa using bd _ (sing ra x)
  have np : (1:ℝ) < Fintype.card W := by exact_mod_cast size
  obtain ⟨J,sp,sb⟩ := compressed r3 ra fr bd
  apply scale_contra np (Nat.cast_pos.mpr ni) bp mp kp
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)) bad
  intro p pp pb pl
  obtain ⟨η,rt⟩ := co.make p pp pb pl
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (energy sp sb pp (pb.trans (co.cap.trans (by norm_num)))) (div_pos mp pl).le) _)
    (sampling sp rt sb)

/-- Choose a single order for every target t. -/
lemma chooseN {D : ℝ} (dp : 0 < D) {t : ℕ} (ht : 3 ≤ t) :
    ∃ n : ℕ, 1 < n ∧ (n:ℝ) ≤ (D+2)*((t:ℝ)*√t/√(log t)) ∧
      D*(t:ℝ)^3 ≤ (n:ℝ)^2 * log n := by
  have tp : (1:ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have t0 : (0:ℝ) < t := by linarith
  have lp := log_pos tp
  let R := (t:ℝ)*√t/√(log t)
  have low : (t:ℝ) ≤ R := by
    unfold R
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [log_le_sub_one_of_pos t0])) t0.le
  have rp := t0.trans_le low
  let n := ⌈(D+1)*R⌉₊
  have lowN : (D+1)*R ≤ n := Nat.le_ceil _
  have tn : (t:ℝ) ≤ n := low.trans ((le_mul_of_one_le_left rp.le (by linarith : 1 ≤ D+1)).trans lowN)
  have nn : (1:ℝ) < n := tp.trans_le tn
  have up : (n:ℝ) < (D+1)*R+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n,by exact_mod_cast nn,by change (n:ℝ) ≤ (D+2)*R; linarith,?_⟩
  have sq : R^2 * log t = (t:ℝ)^3 := by
    unfold R; rw [div_pow,mul_pow,sq_sqrt t0.le,sq_sqrt lp.le]; field_simp
  calc
    _ = D*(R^2*log t) := by rw [sq]
    _ ≤ (D+1)^2*(R^2*log t) := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg D]) (by positivity)
    _ = ((D+1)*R)^2*log t := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) lowN 2)
      (log_le_log t0 tn) lp.le (sq_nonneg _)

theorem ramsey (r : ℕ) (r3 : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      ∃ n : ℕ, (n:ℝ) ≤ C*((t:ℝ)*√t/√(log t)) ∧
        ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
          ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := by
  obtain ⟨D,dp,main⟩ := cubic r r3
  refine ⟨D+2,by linarith,?_⟩
  intro t ht
  obtain ⟨n,hn,sz,bd⟩ := chooseN dp ht
  refine ⟨n,sz,?_⟩
  intro H un fr
  obtain ⟨I,ind,lt⟩ := main (Fin n) H (by simpa using hn) (fun e he => by rw [un e he]; exact ⟨r3,le_rfl⟩) fr
  rw [Fintype.card_fin] at lt
  have ti : t ≤ I.card := by
    by_contra! h
    exact (not_lt.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr h.le) 3) dp.le)) (bd.trans_lt lt)
  obtain ⟨S,s,ct⟩ := exists_subset_card_eq ti
  exact ⟨S,ct,fun e he h => ind e he (h.trans s)⟩
end LooseRamsey
end

open Finset Withdrawal
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
lemma degree_scale {b M c d : ℝ} (hp : 0 < c) (hc : c ≤ b/2) (mp : 0 < M)
    (cm : c ≤ 1/(8*M)) (bc : b ≤ 1/2) (hd : 2 ≤ d) :
    let p := c*√(log d/d)
    0 < p ∧ p ≤ b ∧ 0 < log (b/p) ∧ (M/log (b/p))*d*p^2 ≤ 1/2 := by
  have dp : 0 < d := by linarith
  have lp := log_pos (by linarith : 1 < d)
  have bp : 0 < b := by linarith
  let p := c*√(log d/d)
  have pp : 0 < p := by unfold p; positivity
  have pb : p ≤ c := by
    apply mul_le_of_le_one_right hp.le
    exact Real.sqrt_le_one.mpr ((div_le_one dp).mpr (by linarith [log_le_sub_one_of_pos dp]))
  have sq : p^2 = c^2 * (log d/d) := by unfold p; rw [mul_pow,sq_sqrt (by positivity)]
  have le : √d ≤ (b/p)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),sq]
    have a := mul_le_mul_of_nonneg_left (logsmall dp) (show 0 ≤ √d * c^2 by positivity)
    have e : √d * c^2 * (2*√d) = 2*c^2*d := by
      rw [show √d * c^2 * (2*√d) = 2*c^2*(√d)^2 by ring,sq_sqrt dp.le]
    rw [e] at a
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ dp]
    have cb : 2*c^2 ≤ b^2 := by nlinarith [sq_nonneg c,sq_nonneg (b-2*c),mul_nonneg hp.le (show 0 ≤ b-2*c by linarith)]
    rw [← mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_right cb dp.le)
  have ll := log_le_log (sqrt_pos.mpr dp) le
  rw [log_sqrt dp.le,log_pow] at ll
  norm_num at ll
  have pl : 0 < log (b/p) := by linarith
  refine ⟨pp,pb.trans (by linarith),pl,?_⟩
  change M/log (b/p)*d*p^2 ≤ 1/2
  have mk : M*c^2 ≤ 1/8 := by
    rw [le_div_iff₀ (by positivity)] at cm
    have : c^2 ≤ c := by nlinarith
    linarith only [cm,mul_le_mul_of_nonneg_left this mp.le]
  rw [sq]
  field_simp
  linarith [mul_le_mul_of_nonneg_right mk lp.le]

theorem degree :
    ∃ a : ℝ, 0 < a ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (d : ℝ),
    2 ≤ d → 3*(H.card:ℝ) ≤ Fintype.card V * d → (∀ e ∈ H, e.card = 3) → Free H →
    ∃ I : Finset V, Indept H I ∧ a * Fintype.card V * √(log d/d) ≤ I.card := by
  have k1 : 1 ≤ boundK 3 := by unfold boundK; exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨b,M,co⟩ := costs (by decide : 3 ≤ 3) k1
  let c := min (b/2) (1/(8*M))
  have mp := co.mp
  have bp := co.bp
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c/8,by positivity,?_⟩
  intro W fw dw G d hd avg un fr
  have ra : Rank G 3 := fun e he => by rw [un e he];simp
  have red : Reduced G 3 := fun e he X sub lo _ =>
    (eq_of_subset_of_card_le sub ((un e he).le.trans lo)).symm
  have sp : Sparse G 3 (boundK 3) := ⟨le_rfl,k1,ra,fr,fun P h n =>
    reduceCount ra red 3 P (by omega) (by omega) (.inr n)⟩
  have emp : Indept G ∅ := by
    intro e he h
    have := card_le_card h
    rw [un e he,card_empty] at this
    omega
  obtain ⟨I,ind,bd⟩ := maxInd G ⟨_,emp⟩
  refine ⟨I,ind,?_⟩
  let p := c*√(log d/d)
  obtain ⟨pp,pb,lp,mm⟩ := degree_scale cp (min_le_left _ _) mp (min_le_right _ _) co.cap hd
  obtain ⟨η,rt⟩ := co.make p pp pb lp
  have h := sampling sp rt bd
  have eq : (∑ e ∈ G, p^e.card) = G.card*p^3 := by
    rw [sum_congr rfl (g:=fun _ => p^3) (fun e he => by rw [un e he]),sum_const,nsmul_eq_mul]
  rw [eq] at h
  have cost : M/log (b/p) * (G.card*p^3) ≤ Fintype.card W*p/2 := by
    have weak : (G.card:ℝ) ≤ Fintype.card W*d := by linarith [Nat.cast_nonneg (α:=ℝ) G.card]
    calc
      _ ≤ M/log (b/p) * (Fintype.card W*d*p^3) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right weak (pow_nonneg pp.le _)) (div_pos mp lp).le
      _ = (Fintype.card W*p)*(M/log (b/p)*d*p^2) := by ring
      _ ≤ _ := by rw [div_eq_mul_one_div (Fintype.card W*p)]; exact mul_le_mul_of_nonneg_left mm
                       (mul_nonneg (Nat.cast_nonneg _) pp.le)
  change c / 8 * Fintype.card W * √(log d/d) ≤ (I.card:ℝ)
  rw [show c / 8 * Fintype.card W * √(log d/d) = Fintype.card W*p/8 by unfold p; ring]
  linarith only [h,cost]
end LooseRamsey
end
