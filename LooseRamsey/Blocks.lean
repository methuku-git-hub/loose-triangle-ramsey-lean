module

public import LooseRamsey.Arrangement

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Block

/- A deterministic packing proof of the internal block lemma. At each
stage keep the degree of the shadow small and avoid pairs at distance
two. We choose an edge meeting a definite fraction of the remaining
candidate sets by successive applications of double counting. -/

variable {V Z : Type} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]

lemma pigeon {X Y : Type} {A : Finset X} {B : Finset Y}
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] {L t : ℕ}
    (ha : A.Nonempty) (ht : 0 < t) (hb : B.card ≤ L*t)
    (hr : ∀ x ∈ A, t ≤ (B.filter (R x)).card) :
    ∃ y ∈ B, A.card ≤ L * (A.filter fun x => R x y).card := by
  obtain ⟨x,hx⟩ := ha
  have ne : B.Nonempty := card_pos.mp ((ht.trans_le (hr x hx)).trans_le (card_filter_le _ _))
  obtain ⟨y,hy,hmax⟩ := exists_max_image B (fun y => (A.filter fun x => R x y).card) ne
  refine ⟨y,hy, Nat.le_of_mul_le_mul_right ?_ ht⟩
  calc
    A.card*t = ∑ _x ∈ A, t := by simp
    _ ≤ ∑ x ∈ A, (B.filter (R x)).card := sum_le_sum hr
    _ = ∑ y ∈ B, (A.filter fun x => R x y).card := by
      have eq (s : Finset X) (p : X → Prop) [DecidablePred p] :
          (s.filter p).card = ∑ a ∈ s, if p a then (1:ℕ) else 0 := by simp
      simp_rw [eq]
      rw [sum_comm]
      simp
    _ ≤ ∑ _b ∈ B, (A.filter fun x => R x y).card := sum_le_sum hmax
    _ = B.card * (A.filter fun x => R x y).card := by simp
    _ ≤ _ := by rw [mul_right_comm L]; exact Nat.mul_le_mul_right _ hb

lemma unions {X Y : Type} [DecidableEq Y] (s : Finset X) (f : X → Finset Y)
    {n : ℕ} (b : ∀ x ∈ s, (f x).card ≤ n) : (s.biUnion f).card ≤ s.card*n :=
  card_biUnion_le.trans ((sum_le_sum b).trans (by simp))

structure Groups (V Z : Type) [Fintype V] [Fintype Z] [DecidableEq Z] where
  r : ℕ
  D : ℕ
  A : ℕ
  L : ℕ
  R : ℕ
  k : Fin 4 → V → Z
  c : Fin 4 → V → ℕ
  r3 : 3 ≤ r
  dp : 0 < D
  ap : 0 < A
  lp : 0 < L
  small : r * R^2 ≤ A
  first : 4 * Fintype.card V ≤ L * D
  few : Fintype.card Z * A ≤ D
  sizes : ∀ i z, (univ.filter fun x => k i x = z).card ≤ L*A
  cover : ∀ (T : Fin 4 → Z → Finset ℕ), (∀ i z, (T i z).card ≤ r) →
    (univ.filter fun x => ∀ i, c i x ∈ T i (k i x)).card ≤ r^4 * D

namespace Groups
variable (G : Groups V Z)
def Robust (S : Finset V) (i : Fin 4) (z : Z) :=
  ∀ T : Finset ℕ, T.card ≤ G.r →
   2*G.A ≤ (S.filter fun x => G.k i x = z ∧ G.c i x ∉ T).card

def Start (S : Finset V) (p : Fin 4 × V) :=
  p.2 ∈ S ∧ G.Robust S p.1 (G.k p.1 p.2)

theorem many (S : Finset V) (big : (G.r^4+9)*G.D ≤ S.card) :
    G.D ≤ (univ.filter (G.Start S)).card := by
  have pick (i : Fin 4) (z : Z) :
      ∃ T : Finset ℕ, T.card ≤ G.r ∧
        (¬G.Robust S i z → (S.filter fun x => G.k i x = z ∧ G.c i x ∉ T).card ≤ 2*G.A) := by
    by_cases h : G.Robust S i z
    · exact ⟨∅,by simp,fun hn => (hn h).elim⟩
    · unfold Robust at h
      push Not at h
      obtain ⟨T,ht,he⟩ := h
      exact ⟨T,ht,fun _ => he.le⟩
  choose T hT tail using pick
  let C := univ.filter fun x => ∀ i, G.c i x ∈ T i (G.k i x)
  let B (i : Fin 4) (z : Z) := S.filter fun x =>
    G.k i x = z ∧ G.c i x ∉ T i z ∧ ¬ G.Robust S i z
  have ub (i : Fin 4) (z : Z) : (B i z).card ≤ 2*G.A := by
    by_cases h : G.Robust S i z
    · simp [B,h]
    · apply le_trans _ (tail i z h)
      apply card_le_card
      intro x hx
      obtain ⟨a,b,c,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,b,c⟩
  let E := univ.biUnion fun i => univ.biUnion (B i)
  have ue : E.card ≤ 8*G.D := by
    have be (i) : (univ.biUnion (B i)).card ≤ 2*G.D := by
      apply (unions _ _ (fun z _ => ub i z)).trans
      rw [card_univ,←mul_assoc,mul_comm _ 2,mul_assoc]
      exact Nat.mul_le_mul_left _ G.few
    apply (unions _ _ (fun i _ => be i)).trans
    simp only [card_univ,Fintype.card_fin]
    omega
  let W := univ.filter (G.Start S)
  have hh : S ⊆ C ∪ E ∪ W.image Prod.snd := by
    intro x hx
    by_cases h : ∀ i, G.c i x ∈ T i (G.k i x)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases hr : G.Robust S i (G.k i x)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨mem_univ _,hx,hr⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨hx,rfl,hi,hr⟩⟩⟩))
  have cc : C.card ≤ G.r^4*G.D := G.cover T hT
  have bb := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cc ue)) card_image_le))
  rw [add_mul] at big
  change G.D ≤ W.card
  omega


def Room (N : V → Finset V) := univ.filter fun x => (N x).card + G.r ≤ G.R
def Good (N : V → Finset V) (i : Fin 4) (z : Z) (e : Finset V) : Prop :=
  (∀ x ∈ e, x ∈ G.Room N ∧ G.k i x = z) ∧
  ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.c i x ≠ G.c i y ∧ Disjoint (N x) (N y)
def Permit (e : Finset V) := e.card = G.r ∧ ∃ i : Fin 4, ∃ z,
  (∀ x ∈ e, G.k i x = z) ∧ Set.InjOn (G.c i) (e : Set V)

variable (N : V → Finset V)
def Picks (e : Finset V) (T : Finset (Finset V)) := T.filter fun S => e ⊆ S

lemma grow (lim : ∀ x, (N x).card ≤ G.R)
    (symm : ∀ x y, y ∈ N x → x ∈ N y)
    (i : Fin 4) (z : Z) (j : ℕ) (e : Finset V) (T : Finset (Finset V)) (nt : T.Nonempty)
    (len : e.card + j = G.r) (good : G.Good N i z e)
    (ok : ∀ S ∈ T, e ⊆ S ∧ G.Robust (S ∩ G.Room N) i z) :
    ∃ f, G.Good N i z f ∧ f.card = G.r ∧ T.card ≤ G.L^j * (Picks f T).card := by
  induction j generalizing e T with
  | zero =>
    have eq : Picks e T = T := filter_true_of_mem fun S h => (ok S h).1
    exact ⟨e,good,by simpa using len,by simp [eq]⟩
  | succ j ih =>
    let U := univ.filter fun x => G.k i x = z
    let B := e.biUnion fun x => (N x).biUnion N
    let C := e.image (G.c i)
    let rel (S : Finset V) (x : V) := x ∈ S ∩ G.Room N ∧ G.c i x ∉ C ∧ x ∉ B
    have bb : B.card ≤ G.A := by
      have bd (x) : ((N x).biUnion N).card ≤ G.R^2 :=
        (unions _ _ (fun y _ => lim y)).trans (by rw [sq]; exact Nat.mul_le_mul_right _ (lim x))
      exact (unions _ _ (fun x _ => bd x)).trans
        ((Nat.mul_le_mul_right _ (show e.card ≤ G.r by omega)).trans G.small)
    have each (S) (h : S ∈ T) : G.A ≤ (U.filter (rel S)).card := by
      have lower := (ok S h).2 C (card_image_le.trans (by omega))
      have sub : ((S ∩ G.Room N).filter fun x => G.k i x = z ∧ G.c i x ∉ C) ⊆
          U.filter (rel S) ∪ B := by
        intro x hx
        obtain ⟨m,eq,nc⟩ := mem_filter.mp hx
        by_cases b : x ∈ B
        · exact mem_union_right _ b
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,m,nc,b⟩)
      have := lower.trans ((card_le_card sub).trans (card_union_le _ _))
      omega
    obtain ⟨x,hx,cnt⟩ := pigeon rel nt G.ap (G.sizes i z) each
    have nxt : (T.filter fun S => rel S x).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at cnt
      exact (card_pos.mpr nt).not_ge cnt
    obtain ⟨S,hs⟩ := id nxt
    obtain ⟨m,nc,b⟩ := (mem_filter.mp hs).2
    have ne : x ∉ e := fun a => nc (mem_image_of_mem (G.c i) a)
    have split (y : V) (hy : y ∈ e) : G.c i x ≠ G.c i y ∧ Disjoint (N x) (N y) := by
      refine ⟨fun eq => nc (mem_image.mpr ⟨y,hy,eq.symm⟩),disjoint_left.mpr ?_⟩
      intro w hw hw'
      exact b (mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨w,hw',symm _ _ hw⟩⟩)
    have gn : G.Good N i z (insert x e) := by
      refine ⟨?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨(mem_inter.mp m).2,(mem_filter.mp hx).2⟩
        exact good.1 _ ha
      · intro a ha d hd nd
        rcases mem_insert.mp ha with h|ha <;> rcases mem_insert.mp hd with g|hd
        · exact (nd (h.trans g.symm)).elim
        · subst a; exact split d hd
        · subst d; exact ⟨(split a ha).1.symm,(split a ha).2.symm⟩
        exact good.2 a ha d hd nd
    obtain ⟨f,gf,cf,c⟩ := ih (insert x e) _ nxt (by rw [card_insert_of_notMem ne]; omega)
      gn (by
        intro W hW
        obtain ⟨a,r⟩ := mem_filter.mp hW
        exact ⟨insert_subset (mem_inter.mp r.1).1 (ok W a).1,(ok W a).2⟩)
    have sub : Picks f (T.filter fun S => rel S x) ⊆ Picks f T := by
      intro W h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    refine ⟨f,gf,cf,?_⟩
    rw [pow_succ',mul_assoc]
    exact cnt.trans (Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_left _ (card_le_card sub))))

theorem step (lim : ∀ x, (N x).card ≤ G.R)
    (symm : ∀ x y, y ∈ N x → x ∈ N y)
    (space : (univ \ G.Room N).card ≤ G.D)
    (T : Finset (Finset V)) (nt : T.Nonempty)
    (big : ∀ S ∈ T, (G.r^4+10)*G.D ≤ S.card) :
    ∃ f, G.Permit f ∧ f ⊆ G.Room N ∧
      (∀ x ∈ f, ∀ y ∈ f, x ≠ y → Disjoint (N x) (N y)) ∧
      T.card ≤ G.L^G.r * (Picks f T).card := by
  let rel (S : Finset V) := G.Start (S ∩ G.Room N)
  have many (S) (h : S ∈ T) : G.D ≤ (univ.filter (rel S)).card := by
    apply G.many
    have hi := big S h
    rw [add_mul] at hi ⊢
    have sub : S \ G.Room N ⊆ univ \ G.Room N :=
      sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have hi' := (card_le_card sub).trans space
    have he := card_sdiff_add_card_inter S (G.Room N)
    omega
  obtain ⟨⟨i,x⟩,_,cnt⟩ := pigeon rel nt G.dp (by simpa using G.first) many
  have nn : (T.filter fun S => rel S (i,x)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at cnt
    exact (card_pos.mpr nt).not_ge cnt
  obtain ⟨S,hs⟩ := id nn
  have h : x ∈ G.Room N := (mem_inter.mp (mem_filter.mp hs).2.1).2
  have g : G.Good N i (G.k i x) {x} := by simp [Good,h]
  obtain ⟨f,gf,cf,c⟩ := G.grow N lim symm i (G.k i x) (G.r-1) {x} _ nn
    (by have := G.r3; simp; omega) g (by
      intro W hw
      obtain ⟨a,b⟩ := (mem_filter.mp hw).2
      exact ⟨singleton_subset_iff.mpr (mem_inter.mp a).1,b⟩)
  have sub : Picks f (T.filter fun S => rel S (i,x)) ⊆ Picks f T := by
    intro W hw
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  refine ⟨f,⟨cf,i,_,fun y hy => (gf.1 y hy).2,?_⟩,fun y hy => (gf.1 y hy).1,
    fun y hy z hz n => (gf.2 y hy z hz n).2,?_⟩
  · intro a ha b hb eq
    exact Classical.byContradiction fun n => (gf.2 a ha b hb n).1 eq
  · have e : G.L^G.r = G.L * G.L^(G.r-1) := by
      rw [←pow_succ', Nat.sub_add_cancel (by have := G.r3; omega)]
    rw [e,mul_assoc]
    exact cnt.trans (Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_left _ (card_le_card sub))))


/-- Shadow sets N may contain the vertex itself. -/
structure State (H : Finset (Finset V)) (N : V → Finset V) (n : ℕ) : Prop where
  lim : ∀ x, (N x).card ≤ G.R
  symm : ∀ x y, y ∈ N x → x ∈ N y
  mass : ∑ x, (N x).card ≤ n*G.r^2
  shape : ∀ e ∈ H, G.Permit e
  nbr : ∀ e ∈ H, ∀ x ∈ e, e ⊆ N x
  safe : ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, Higher.Meet (e : Set V) (f : Set V) (g : Set V) → False

variable {G N} {H : Finset (Finset V)} {n : ℕ}
lemma add (st : G.State H N n) {e : Finset V} (he : G.Permit e) (room : e ⊆ G.Room N)
    (far : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → Disjoint (N x) (N y)) :
    ∃ N', G.State (insert e H) N' (n+1) := by
  let M (x) := if x ∈ e then N x ∪ e else N x
  have le (x) : N x ⊆ M x := by unfold M; split <;> simp
  have pair (x) (hx : x ∈ e) : e ⊆ M x := by simp [M,hx]
  have bnd (x) : (M x).card ≤ (N x).card + if x ∈ e then G.r else 0 := by
    by_cases h : x ∈ e
    · simpa [M,h,he.1] using card_union_le (N x) e
    · simp [M,h]
  refine ⟨M,?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ e
    · exact (bnd x).trans (by rw [ite_eq_left h]; exact (mem_filter.mp (room h)).2)
    simpa [M,h] using st.lim x
  · intro x y h
    by_cases a : x ∈ e
    · rw [show M x = N x ∪ e by simp [M,a]] at h
      rcases mem_union.mp h with h|h
      · exact le _ (st.symm x y h)
      exact pair _ h a
    exact le _ (st.symm x y (by simpa [M,a] using h))
  · apply (sum_le_sum (fun x _ => bnd x)).trans
    rw [sum_add_distrib, sum_ite_mem,univ_inter,sum_const,he.1,smul_eq_mul,add_mul,one_mul]
    exact Nat.add_le_add st.mass (by rw [sq])
  · intro f hf
    rcases mem_insert.mp hf with rfl|a
    · exact he
    exact st.shape f a
  · intro f hf x hx
    rcases mem_insert.mp hf with rfl|a
    · exact pair _ hx
    exact (st.nbr f a x hx).trans (le _)
  · have new (f : Finset V) (hf : f ∈ insert e H) (g : Finset V)
        (hg : g ∈ insert e H) (t : Higher.Meet (e : Set V) (f : Set V) (g : Set V)) : False := by
      rcases mem_insert.mp hf with rfl|hf
      · exact t.no _ t.ze t.ze t.zg
      rcases mem_insert.mp hg with rfl|hg
      · exact t.no _ t.xe t.xf t.xe
      exact disjoint_left.mp (far _ t.xe _ t.ze t.zx.symm)
        (st.nbr f hf _ t.xf t.yf) (st.nbr g hg _ t.zg t.yg)
    intro a ha b hb c hc t
    rcases mem_insert.mp ha with rfl|a'
    · exact new b hb c hc t
    rcases mem_insert.mp hb with rfl|b'
    · exact new c hc a ha t.rot
    rcases mem_insert.mp hc with rfl|c'
    · exact new a ha b hb t.rot.rot
    exact st.safe a a' b b' c c' t

variable (G)
def Bad (H : Finset (Finset V)) :=
  univ.filter fun S => (G.r^4+10)*G.D ≤ S.card ∧ ∀ e ∈ H, ¬ e ⊆ S

lemma iterate (j : ℕ) (budget : j*G.r^2 + G.D*G.r < G.D*G.R) :
    ∃ H N, G.State H N j ∧
      ((G.Bad H).card:ℝ) ≤ (2:ℝ)^(Fintype.card V) *
        (1-1/((G.L:ℝ)^G.r))^j := by
  have lp : (1:ℝ) ≤ G.L^G.r := one_le_pow₀ (by exact_mod_cast G.lp)
  have hp : 0 < (G.L:ℝ)^G.r := by linarith
  have nn : 0 ≤ 1-1/((G.L:ℝ)^G.r) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  induction j with
  | zero =>
    refine ⟨∅,fun _ => ∅,⟨by simp,by simp,by simp,by simp,by simp,by simp⟩,?_⟩
    have h := card_le_univ (G.Bad ∅)
    simp only [Fintype.card_finset] at h
    rw [pow_zero,mul_one]
    exact_mod_cast h
  | succ j ih =>
    rw [Nat.succ_mul] at budget
    obtain ⟨H,N,st,ih⟩ := ih (by omega)
    by_cases empty : G.Bad H = ∅
    · refine ⟨H,N,{ st with mass := st.mass.trans (by rw [Nat.succ_mul]; omega) },?_⟩
      rw [empty,card_empty,Nat.cast_zero]
      positivity
    have space : (univ \ G.Room N).card ≤ G.D := by
      let E := univ \ G.Room N
      by_contra! lt
      have a : G.r ≤ G.R := by
        have : G.D*G.r < G.D*G.R := by omega
        exact (Nat.lt_of_mul_lt_mul_left this).le
      have low : E.card*(G.R-G.r) ≤ j*G.r^2 := by
        calc
          _ = ∑ _x ∈ E, (G.R-G.r) := by simp
          _ ≤ ∑ x ∈ E, (N x).card := by
            apply sum_le_sum
            intro x hx
            have b := (mem_sdiff.mp hx).2
            simp [Room] at b
            omega
          _ ≤ _ := (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans st.mass
      have u := (Nat.mul_le_mul_right _ lt.le).trans low
      rw [Nat.mul_sub] at u
      omega
    obtain ⟨e,pe,re,fe,cnt⟩ := G.step N st.lim st.symm space _ (nonempty_iff_ne_empty.mpr empty)
      (fun _ h => (mem_filter.mp h).2.1)
    obtain ⟨M,s⟩ := add st pe re fe
    refine ⟨insert e H,M,s,?_⟩
    have h : G.Bad (insert e H) = (G.Bad H).filter fun S => ¬e ⊆ S := by
      ext S
      simp only [Bad,mem_filter,mem_univ,true_and,forall_mem_insert]
      tauto
    have num := card_filter_add_card_filter_not (s := G.Bad H) (fun S => e ⊆ S)
    rw [h,pow_succ,←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih nn)
    have k : ((G.Bad H).card:ℝ) ≤ (G.L:ℝ)^G.r * (Picks e (G.Bad H)).card := by exact_mod_cast cnt
    have z := (div_le_iff₀ hp).mpr (k.trans (mul_comm _ _).le)
    have u := congrArg (fun b : ℕ => (b:ℝ)) num
    rw [Nat.cast_add] at u
    unfold Picks at z
    rw [mul_sub,mul_one,←mul_div_assoc,mul_one]
    linarith

theorem build (cap : (2 * Fintype.card V * G.L^G.r)*G.r^2 + G.D*G.r < G.D*G.R)
    (pos : 0 < Fintype.card V) :
    ∃ H : Finset (Finset V), (∀ e ∈ H, G.Permit e) ∧
      (∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ¬Higher.Loose (e : Set V) (f : Set V) (g : Set V)) ∧
      ∀ S : Finset V, (∀ e ∈ H, ¬e ⊆ S) → S.card < (G.r^4+10)*G.D := by
  obtain ⟨H,N,st,u⟩ := G.iterate _ cap
  have lp : (1:ℝ) ≤ (G.L:ℝ)^G.r := one_le_pow₀ (by exact_mod_cast G.lp)
  have hp : 0 < (G.L:ℝ)^G.r := by linarith
  have v : (0:ℝ) < Fintype.card V := by exact_mod_cast pos
  have e := Fibers.avoid (p := 1/((G.L:ℝ)^G.r)) ((div_le_iff₀ hp).mpr (by linarith))
      (2*Fintype.card V*G.L^G.r)
  have z : ((G.Bad H).card:ℝ) < 1 := by
    apply lt_of_le_of_lt (u.trans (mul_le_mul_of_nonneg_left e (by positivity)))
    have a : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) a _) (exp_pos _).le)
    rw [←exp_nat_mul,←exp_add,exp_lt_one_iff]
    push_cast
    field_simp
    linarith
  refine ⟨H,st.shape,?_,?_⟩
  · intro e he f hf g hg t
    exact (Higher.meet_of_loose t).elim (st.safe _ he _ hf _ hg)
  · intro S h
    by_contra! g
    have w : S ∈ G.Bad H := mem_filter.mpr ⟨mem_univ _,g,h⟩
    have a : (G.Bad H).card < 1 := by exact_mod_cast z
    exact (card_pos.mpr ⟨S,w⟩).not_ge (by omega)
end Groups
end Block
