module

public import LooseRamsey.Selection

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# The upper bounds for independent sets and Ramsey numbers
-/

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
lemma logsmall {n : ℝ} (hn : 0 < n) : log n ≤ 2*√n := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hn)
  rw [log_sqrt hn.le] at h
  linarith

lemma logroom {n u b D : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (big : 16000/b^3 ≤ D) (size : D*u^3 ≤ n^2*log n) :
    20*u/n ≤ b ∧ log n ≤ 6 * log (b/(20*u/n)) := by
  have np : 0 < n := by linarith
  have root : 0 < √n := sqrt_pos.mpr np
  have bound := (mul_le_mul_of_nonneg_right big (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left (logsmall np) (sq_nonneg n)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at bound
  have step : √n ≤ (b/(20*u/n))^3 := by
    rw [div_div_eq_mul_div,div_pow,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ root
    calc
      _ = n * (20*u)^3 := by rw [mul_right_comm,← sq,sq_sqrt np.le]
      _ ≤ (b*n)^3 * √n := by linarith only [mul_le_mul_of_nonneg_left bound np.le]
  have sr := log_le_log root step
  rw [log_sqrt np.le,log_pow] at sr
  norm_num at sr
  have pl : log n ≤ 6*log (b/(20*u/n)) := by linarith
  have one : 1 < b/(20*u/n) := by
    by_contra! small
    linarith [log_pos hn,log_nonpos (by positivity) small]
  exact ⟨((one_lt_div (by positivity)).mp one).le,pl⟩

lemma scale_contra {n u b D M k : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (hm : 0 < M) (hk : 0 < k) (big : 16000/b^3 ≤ D) (large : 200000*k*M ≤ D)
    (size : D*u^3 ≤ n^2*log n)
    (core : ∀ p : ℝ, 0 < p → p ≤ b → 0 < log (b/p) →
      n*p - M/log (b/p)*(n*(3*u*k)*p^3 + n*(n*k)*p^4) ≤ 10*u) : False := by
  have np : 0 < n := by linarith
  let p := 20*u/n
  let L := log (b/p)
  obtain ⟨pb,ll⟩ := logroom hn hu hb big size
  have lp : 0 < L := by unfold L p; linarith [log_pos hn]
  have h := core p (by unfold p; positivity) pb lp
  have st : n*p = 20*u := by unfold p; field_simp
  have en : n*(3*u*k)*p^3 + n*(n*k)*p^4 = 184000*k*u^4/n^2 := by
    unfold p; field_simp; ring
  rw [st,en] at h
  have h' : 10*u ≤ M/L * (184000*k*u^4/n^2) := by unfold L; linarith only [h]
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)] at h'
  have cost := (mul_le_mul_of_nonneg_right large (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left ll (sq_nonneg n)))
  change 200000*k*M*u^3 ≤ n^2*(6*L) at cost
  linarith only [h',mul_le_mul_of_nonneg_right cost hu.le,
    show 0 < k*M*u^4 by positivity]
end LooseRamsey
end

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
variable {H : Family V}

/-- The expandable pairs furnished by the bounded-codegree reduction
satisfy exactly the two hypotheses needed in the selection lemma. -/
lemma common (sp : Sparse H r K) (kr : r ≤ K) (bd : Bounded H t) {p : ℝ}
    (pp : 0 < p) (p1 : p < 1) :
    Fintype.card V * p - (((K:ℝ)+2)/5)/log (1/p) * (∑ e ∈ H, p^e.card) ≤ 10*t := by
  let P := univ.filter fun e : Finset V => e.card = 2 ∧ Expand H r e
  have ex (e : Finset V) (he : e ∈ H ∪ P) : Expand H r e :=
    (mem_union.mp he).elim exEdge (fun hp => (mem_filter.mp hp).2.2)
  have g : Permitted H P r K := ⟨sp.r3,kr,sp.rank.allowPairs,fun _ h => (mem_filter.mp h).2.1,
    fun _ he _ hf _ hg => exFree sp.rank sp.free (ex _ he) (ex _ hf) (ex _ hg),
    fun e he np => sp.code e he (fun a => np (mem_filter.mpr ⟨mem_univ _,he,a⟩))⟩
  have z := selection g sp.rank bd univ pp p1
  have eq : inside H univ = H := filter_true_of_mem (fun _ _ => subset_univ _)
  rw [div_div]
  rwa [card_univ,eq] at z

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
  let M : ℝ := ((K:ℝ)+2)/5
  have mp : 0 < M := by unfold M; positivity
  have bp : (0:ℝ) < 1 := by norm_num
  let D := 16000/(1:ℝ)^3 + 200000*K*M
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
  have p1 : p < 1 := (one_lt_div pp).mp (lt_of_not_ge (fun e => pl.not_ge (log_nonpos (by positivity) e)))
  have kr : r ≤ K := (show r ≤ 2*r+1 by omega).trans (Nat.le_self_pow (by omega : r ≠ 0) _)
  have sam := common sp kr sb pp p1
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (energy sp sb pp pb) (div_pos mp pl).le) _) sam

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

open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
/-- The degree consequence of Theorem 3.1, with the explicit constant 1/30. -/
theorem degree (H : Family V) (d : ℝ) (hd : 2 ≤ d)
    (avg : 3*(H.card:ℝ) ≤ Fintype.card V * d) (un : ∀ e ∈ H, e.card = 3) (fr : Free H) :
    ∃ I : Finset V, Indept H I ∧ (1/30:ℝ) * Fintype.card V * √(log d/d) ≤ I.card := by
  have dp : 0 < d := by linarith
  have lp := log_pos (by linarith : 1 < d)
  let p := (1/2:ℝ)*√(log d/d)
  have pp : 0 < p := by unfold p; positivity
  have p1 : p < 1 := by
    have u : √(log d/d) ≤ 1 := sqrt_le_one.mpr ((div_le_one dp).mpr (by linarith [log_le_sub_one_of_pos dp]))
    unfold p; linarith
  obtain ⟨I,ind,k⟩ := weighted un fr pp p1 (w:=fun _ => p) (fun _ => ⟨pp.le,le_rfl⟩)
  refine ⟨I,ind,?_⟩
  have sq : p^2 = (1/2:ℝ)^2 * (log d/d) := by unfold p; rw [mul_pow,sq_sqrt (by positivity)]
  have le : √d ≤ (1/p)^2 := by
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),sq,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ dp]
    have z := mul_le_mul_of_nonneg_left (logsmall dp) (sqrt_nonneg d)
    rw [mul_left_comm,← _root_.sq,sq_sqrt dp.le] at z
    linarith
  have ll := log_le_log (sqrt_pos.mpr dp) le
  rw [log_sqrt dp.le,log_pow] at ll
  norm_num at ll
  have pl : 0 < log (1/p) := log_pos ((one_lt_div pp).mpr p1)
  have pc : d*p^2 ≤ log (1/p) := by
    rw [sq,mul_left_comm,mul_div_cancel₀ _ dp.ne',one_div (a:=p),log_inv]
    linarith
  have price : (H.card:ℝ)*p^3/log (1/p) ≤ Fintype.card V*p/3 := by
    rw [div_le_iff₀ pl]
    have u := mul_le_mul_of_nonneg_right avg (pow_nonneg pp.le 3)
    have y := mul_le_mul_of_nonneg_left pc (show 0 ≤ Fintype.card V*p by positivity)
    linarith only [u,y]
  have eq : (∑ e ∈ H, ∏ _v ∈ e, p) = (H.card:ℝ)*p^3 := by
    rw [sum_congr rfl (g:=fun _ => p^3) (fun e he => by rw [prod_const,un e he]),
      sum_const,nsmul_eq_mul]
  rw [eq,sum_const,card_univ,nsmul_eq_mul] at k
  unfold p at price k
  linarith only [k,price]
end LooseRamsey
end
