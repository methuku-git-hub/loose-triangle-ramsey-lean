module

public import LooseRamsey.Block

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-!
# Patterns of agreement and pruning
-/

open Finset
open scoped Classical
noncomputable section

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {A I : Type} [DecidableEq A] [DecidableEq I] [Fintype I] {D : Finset I}
    {E W : Finset A} {w : A → I → ℕ} {K d : ℕ}

def Sun (w : A → I → ℕ) (E : Finset A) (D : Finset I) :=
  ∀ i ∈ D, (∀ x ∈ E, ∀ y ∈ E, w x i = w y i) ∨ Set.InjOn (fun x => w x i) (E : Set A)

def petals (d K : ℕ) := K*(d*K+1)^d

lemma without_sun (w : A → I → ℕ) (E : Finset A) (d K : ℕ)
    (D : Finset I) (size : D.card ≤ d)
    (h : ∀ T ⊆ E, Sun w T D → T.card < K) :
    E.card ≤ K*(d*K+1)^D.card := by
  induction D using Finset.strongInductionOn generalizing E with
  | _ D ih =>
    by_cases emp : D = ∅
    · subst D
      have e := h E Subset.rfl (by simp [Sun])
      simpa using e.le
    let Good := fun T : Finset A => ∀ i ∈ D, Set.InjOn (fun x => w x i) (T : Set A)
    obtain ⟨B,b,opt⟩ := exists_max_image (E.powerset.filter Good) card
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Good]⟩⟩
    obtain ⟨sub,inj⟩ := mem_filter.mp b
    have bk := h B (mem_powerset.mp sub) (fun i hi => .inr (inj i hi))
    have touch (x) (hx : x ∈ E) : ∃ y ∈ B, ∃ i ∈ D, w x i = w y i := by
      by_contra! z
      have out : x ∉ B := fun m => by
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr emp
        exact z x m i hi rfl
      have add : Good (insert x B) := by
        intro i hi a ha c hc t
        rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hc with rfl|v
        · rfl
        · exact (z _ v _ hi t).elim
        · exact (z _ u _ hi t.symm).elim
        · exact inj i hi u v t
      have bigger := opt (insert x B)
        (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp sub)),add⟩)
      rw [card_insert_of_notMem out] at bigger
      omega
    let F := fun p : A × I => E.filter fun x => w x p.2 = w p.1 p.2
    have top : 0 < D.card := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
    refine le_trans (byCover E (B ×ˢ D) F (K*(d*K+1)^(D.card-1)) ?_ ?_) ?_
    · intro x hx
      obtain ⟨y,hy,i,hi,k⟩ := touch x hx
      exact ⟨(y,i),mem_product.mpr ⟨hy,hi⟩,mem_filter.mpr ⟨hx,k⟩⟩
    · rintro ⟨y,i⟩ hp
      have hi : i ∈ D := (mem_product.mp hp).2
      rw [←card_erase_of_mem hi]
      refine ih _ (erase_ssubset hi) _ ((card_le_card (erase_subset _ _)).trans size) ?_
      intro T subT sun
      apply h T (subT.trans (filter_subset _ _))
      intro j hj
      by_cases e : j = i
      · subst j
        exact .inl fun x hx a ha => (mem_filter.mp (subT hx)).2.trans (mem_filter.mp (subT ha)).2.symm
      exact sun j (mem_erase.mpr ⟨e,hj⟩)
    · rw [card_product]
      have n : B.card*D.card ≤ d*K+1 := by
        rw [mul_comm]
        exact (Nat.mul_le_mul size bk.le).trans (Nat.le_succ _)
      apply (Nat.mul_le_mul_right _ n).trans
      rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel top]

lemma sunflower (w : A → I → ℕ) (E : Finset A) (K : ℕ) (d : ℕ)
    (n : Fintype.card I ≤ d) (h : petals d K < E.card) :
    ∃ W ⊆ E, K ≤ W.card ∧ ∃ D : Finset I, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ties w x y = D := by
  by_contra! bad
  have cost := without_sun w E d K univ (by simpa) (by
    intro T t s
    by_contra! nn
    obtain ⟨x,hx,y,hy,ne,o⟩ := bad T t nn
      (univ.filter fun i => ∀ a ∈ T, ∀ b ∈ T, w a i = w b i)
    apply o
    unfold ties
    apply filter_congr
    intro i hi
    refine ⟨fun eq => ?_,fun all => all _ hx _ hy⟩
    exact (s i hi).resolve_right (fun f => ne (f hx hy eq)))
  rw [card_univ] at cost
  exact h.not_ge (cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) n)))
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {E F : Finset A} {f : A → B} {g : A → C} {j : A → D} {K L M : ℕ}

def cluster (E : Finset A) (f : A → B) (x : A) := E.filter fun a => f a = f x

lemma smaller (E : Finset A) (f : A → B) (x : A) (hx : x ∈ E) :
    E \ cluster E f x ⊂ E ∧ E.card = (E \ cluster E f x).card + (cluster E f x).card ∧
    ((E \ cluster E f x).image f).card < (E.image f).card := by
  have h : x ∈ cluster E f x := mem_filter.mpr ⟨hx,rfl⟩
  have eq : E.card = (E \ cluster E f x).card + (cluster E f x).card :=
    (card_sdiff_add_card_eq_card (filter_subset _ E)).symm
  refine ⟨ssubset_iff_of_subset sdiff_subset |>.mpr
    ⟨x,hx,fun t => (mem_sdiff.mp t).2 h⟩,eq,card_lt_card ?_⟩
  refine (ssubset_iff_of_subset (image_mono f sdiff_subset)).mpr ⟨f x,mem_image_of_mem _ hx,?_⟩
  intro k
  obtain ⟨y,m,t⟩ := mem_image.mp k
  exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)

/-- Remove small fibres in three partitions. Each removal is paid for
by a value that disappears from the corresponding image. -/
theorem prune (E : Finset A) (f : A → B) (g : A → C) (j : A → D)
    (K L M : ℕ) (rich : K*(E.image f).card + L*(E.image g).card + M*(E.image j).card < E.card) :
    ∃ F, F ⊆ E ∧ F.Nonempty ∧ ∀ x ∈ F, K < (cluster F f x).card ∧
      L < (cluster F g x).card ∧ M < (cluster F j x).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have take (T) (st : T ⊂ E)
        (bound : K*(T.image f).card + L*(T.image g).card + M*(T.image j).card < T.card) : ∃ F,
          F ⊆ E ∧ F.Nonempty ∧ ∀ x ∈ F, K < (cluster F f x).card ∧
          L < (cluster F g x).card ∧ M < (cluster F j x).card := by
      obtain ⟨F,a,b,c⟩ := ih T st bound
      exact ⟨F,a.trans st.subset,b,c⟩
    by_cases ok : ∀ x ∈ E, K < (cluster E f x).card ∧
        L < (cluster E g x).card ∧ M < (cluster E j x).card
    · exact ⟨E,Subset.rfl,card_pos.mp (by omega),ok⟩
    push Not at ok
    obtain ⟨x,hx,bad⟩ := ok
    have pay {Y : Type} [DecidableEq Y] (v : A → Y) (c : ℕ) := by
      have a := (smaller E v x hx).2.2
      have t := Nat.mul_le_mul_left c a
      rw [Nat.mul_succ] at t
      exact t
    have weak {Y : Type} [DecidableEq Y] {Z : Type} (v : A → Z) [DecidableEq Z]
        (w : A → Y) (c : ℕ) := Nat.mul_le_mul_left c (card_le_card (image_mono
      (show E \ cluster E v x ⊆ E from sdiff_subset) (f:=w)))
    by_cases a : K < (cluster E f x).card
    case neg =>
      obtain ⟨s,eq,_⟩ := smaller E f x hx
      apply take _ s
      have h₁ := pay f K
      have h₂ := weak f g L
      have h₃ := weak f j M
      omega
    by_cases k : L < (cluster E g x).card
    case neg =>
      obtain ⟨s,eq,_⟩ := smaller E g x hx
      apply take _ s
      have h₁ := weak g f K
      have h₂ := pay g L
      have h₃ := weak g j M
      omega
    have v := bad a k
    obtain ⟨s,eq,_⟩ := smaller E j x hx
    apply take _ s
    have h₁ := weak j f K
    have h₂ := weak j g L
    have h₃ := pay j M
    omega

theorem group (P : Finset A → Prop) (K : ℕ) (size : ∀ B, P B → K ≤ B.card)
    (pos : 0 < K) (E : Finset A) :
    ∃ (F : Finset A) (f : A → Finset A), F ⊆ E ∧
      (∀ x ∈ F, x ∈ f x ∧ f x ⊆ F ∧ P (f x)) ∧
      K*(F.image f).card ≤ F.card ∧ ∀ B ⊆ E \ F, ¬ P B := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases ex : ∃ B ⊆ E, P B
    case neg =>
      push Not at ex
      exact ⟨∅,fun _ => ∅,empty_subset _,by simp,by simp,by simpa⟩
    obtain ⟨B,s,p⟩ := ex
    obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_le (size B p))
    obtain ⟨F,f,sub,good,le,h⟩ := ih (E \ B) ((ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,s hx,fun t => (mem_sdiff.mp t).2 hx⟩)
    let v := fun x => if x ∈ B then B else f x
    have b (x) (t : x ∈ F) : x ∉ B := (mem_sdiff.mp (sub t)).2
    have d : Disjoint F B := disjoint_left.mpr b
    refine ⟨B ∪ F,v,union_subset s (sub.trans sdiff_subset),?_,?_,?_⟩
    · intro x m
      rcases mem_union.mp m with k|k
      · simp only [v,ite_eq_left k]
        exact ⟨k,subset_union_left,p⟩
      simp only [v,ite_eq_right (b x k)]
      exact ⟨(good _ k).1,(good _ k).2.1.trans subset_union_right,(good _ k).2.2⟩
    · have sub : (B ∪ F).image v ⊆ insert B (F.image f) := by
        intro Y m
        obtain ⟨x,hx,rfl⟩ := mem_image.mp m
        rcases mem_union.mp hx with k|k
        · simp [v,k]
        simp only [v,ite_eq_right (b _ k)]
        exact mem_insert_of_mem (mem_image_of_mem _ k)
      rw [card_union_of_disjoint d.symm]
      apply (Nat.mul_le_mul_left K ((card_le_card sub).trans (card_insert_le _ _))).trans
      rw [Nat.mul_succ]
      have := size B p
      omega
    intro T m
    apply h
    intro x hx
    obtain ⟨e,u⟩ := mem_sdiff.mp (m hx)
    simp only [mem_union,not_or] at u
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,u.1⟩,u.2⟩

end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {A B I : Type} [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
    {E F : Finset A} {f : A → B} {K L M N d : ℕ}

def Rich (P : Finset A → Prop) (K : ℕ) (E : Finset A) (x : A) :=
  ∃ G ⊆ E, x ∈ G ∧ K ≤ G.card ∧ P G

def Hered (P : Finset A → Prop) := ∀ F G, F ⊆ G → P G → P F

lemma clean_one (f : A → B) (E : Finset A) (P : Finset A → Prop) (down : Hered P)
    (N K : ℕ) (pk : 0 < K)
    (bad : ∀ F ⊆ E, F.Nonempty → (∀ x ∈ F, N < (cluster F f x).card ∧ Rich P K F x) → False) :
    ∃ F ⊆ E, E.card ≤ F.card + 2*N*(E.image f).card ∧ ∀ G ⊆ F, 2*K ≤ G.card → ¬P G := by
  obtain ⟨D,g,s,ok,le,out⟩ := group (fun G => 2*K ≤ G.card ∧ P G) (2*K) (fun _ h => h.1)
    (by omega) E
  refine ⟨E \ D,sdiff_subset,?_,fun G t h p => out _ t ⟨h,p⟩⟩
  have cnt : D.card ≤ N*(D.image f).card + K*(D.image g).card + 0*(D.image g).card := by
    by_contra! nn
    obtain ⟨T,t,nt,v⟩ := prune D f g g N K 0 nn
    apply bad T (t.trans s) nt
    intro x hx
    refine ⟨(v _ hx).1,cluster T g x,filter_subset _ _,mem_filter.mpr ⟨hx,rfl⟩,
      (v _ hx).2.1.le,down _ (g x) ?_ (ok _ (t hx)).2.2.2⟩
    intro y m
    obtain ⟨hy,eq⟩ := mem_filter.mp m
    exact eq ▸ (ok y (t hy)).1
  have small := Nat.mul_le_mul_left N (card_le_card (image_mono f s))
  have eq := card_sdiff_add_card_eq_card s
  rw [mul_assoc] at le ⊢
  omega

theorem clean (f : A → B) (E : Finset A) (P : I → Finset A → Prop)
    (down : ∀ i, Hered (P i)) (N K : ℕ) (pk : 0 < K)
    (bad : ∀ i, ∀ F ⊆ E, F.Nonempty →
      (∀ x ∈ F, N < (cluster F f x).card ∧ Rich (P i) K F x) → False) :
    ∃ F ⊆ E, E.card ≤ F.card + Fintype.card I*(2*N*(E.image f).card) ∧
      ∀ i, ∀ G ⊆ F, 2*K ≤ G.card → ¬P i G := by
  suffices ∀ S : Finset I, ∃ F ⊆ E, E.card ≤ F.card + S.card*(2*N*(E.image f).card) ∧
      ∀ i ∈ S, ∀ G ⊆ F, 2*K ≤ G.card → ¬P i G by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨E,Subset.rfl,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,t,u,h⟩ := ih
    obtain ⟨F,v,w,c⟩ := clean_one f T (P i) (down i) N K pk
      (fun Y y => bad i Y (y.trans t))
    have q := Nat.mul_le_mul_left (2*N) (card_le_card (image_mono f t))
    refine ⟨F,v.trans t,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.succ_mul]
      omega
    intro j m G s
    rcases mem_insert.mp m with rfl|z
    · exact c _ s
    exact h j z _ (s.trans v)

def Uniform (w : A → I → ℕ) (t : A → B) (D : Finset I) (F : Finset A) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → t x = t y ∧ ties w x y = D

lemma split_groups (w : A → I → ℕ) (t : A → B) (E : Finset A) (K : ℕ)
    (pk : 0 < K) (d : ℕ) (n : Fintype.card I ≤ d) :
    ∃ (F : Finset A) (g : A → Finset A) (v : A → Finset I), F ⊆ E ∧
      (∀ x ∈ F, x ∈ g x ∧ Uniform w t (v x) (g x)) ∧
      K*(F.image g).card ≤ E.card ∧ E.card ≤ F.card + (E.image t).card*petals d K := by
  obtain ⟨F,g,s,a,ct,out⟩ := group
    (fun G => K ≤ G.card ∧ ∃ D, Uniform w t D G) K (fun _ h => h.1) pk E
  choose! v hv using fun x hx => (a x hx).2.2.2
  refine ⟨F,g,v,s,fun x m => ⟨(a x m).1,hv x m⟩,ct.trans (card_le_card s),?_⟩
  have z := card_sdiff_add_card_eq_card s
  rw [←z,add_comm]
  apply Nat.add_le_add_left
  let B := fun y => (E \ F).filter fun e => t e = y
  refine byCover _ _ B _ (fun x m => ⟨t x,mem_image_of_mem t (mem_sdiff.mp m).1,
    mem_filter.mpr ⟨m,rfl⟩⟩) ?_
  intro y _
  by_contra! p
  obtain ⟨W,f,sz,D,g⟩ := sunflower w (B y) K d n p
  apply out _ (f.trans (filter_subset _ _))
  exact ⟨sz,D,fun x hx u hu m => ⟨(mem_filter.mp (f hx)).2.trans (mem_filter.mp (f hu)).2.symm,
    g x hx u hu m⟩⟩
end LooseRamsey.Cyc

namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

variable {A B I : Type} [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
    {E F : Finset A} {f : A → B} {K L M N d : ℕ}

def amp (d : ℕ) := 2^d*2^d
def waste (d K : ℕ) := petals d (4*amp d*K)

lemma amp_pos (d : ℕ) : 0 < amp d := by unfold amp;positivity

lemma enough (w : A → I → ℕ) (t u : A → B) (E : Finset A) (f : A → B)
    (K N d : ℕ) (n : Fintype.card I ≤ d) (pk : 0 < K)
    (bad : ∀ (X Y : Finset I), ∀ F ⊆ E, F.Nonempty →
      (∀ x ∈ F, N < (cluster F f x).card ∧ Rich (Uniform w t X) K F x ∧
        Rich (Uniform w u Y) K F x) → False) :
    E.card ≤ 2*(amp d*(N*(E.image f).card)) +
      2*((E.image t).card*waste d K+(E.image u).card*waste d K) := by
  let C := amp d
  have cp : 0 < C := amp_pos _
  let L := 4*C*K
  have pl : 0 < L := by unfold L; positivity
  obtain ⟨A₁,p,v,a₁,h₁,y₁,z₁⟩ := split_groups w t E L pl d n
  obtain ⟨A₂,q,s,a₂,h₂,y₂,z₂⟩ := split_groups w u E L pl d n
  let D := A₁ ∩ A₂
  have d₁ : D ⊆ A₁ := inter_subset_left
  have d₂ : D ⊆ A₂ := inter_subset_right
  have size : E.card ≤ D.card + ((E.image t).card*waste d K+(E.image u).card*waste d K) := by
    change E.card ≤ (A₁ ∩ A₂).card + ((E.image t).card*petals d L+(E.image u).card*petals d L)
    have z := card_union_add_card_inter A₁ A₂
    have h := card_le_card (union_subset a₁ a₂)
    omega
  by_cases ne : D.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at size
    omega
  obtain ⟨F,r,m,b,c⟩ := popular D ne fun x => (v x,s x)
  have bound : D.card ≤ C*F.card := by
    rw [Fintype.card_prod,Fintype.card_finset] at b
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) n
    exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le))
  obtain ⟨x,hx⟩ := m
  have fe := (r.trans d₁).trans a₁
  have low : F.card ≤ N*(F.image f).card + K*(F.image p).card + K*(F.image q).card := by
    by_contra! cost
    obtain ⟨T,sub,ne,sz⟩ := prune F f p q N K K cost
    apply bad (v x) (s x) T (sub.trans fe) ne
    intro i hi
    obtain ⟨ci,cp,cq⟩ := sz i hi
    have eq := Prod.mk.inj (c x hx i (sub hi))
    have e₁ (j) (m : j ∈ cluster T p i) : j ∈ p i := by
      obtain ⟨tj,h⟩ := mem_filter.mp m
      exact h ▸ (h₁ j (d₁ (r (sub tj)))).1
    have e₂ (j) (m : j ∈ cluster T q i) : j ∈ q i := by
      obtain ⟨tj,h⟩ := mem_filter.mp m
      exact h ▸ (h₂ j (d₂ (r (sub tj)))).1
    rw [eq.1,eq.2]
    refine ⟨ci,⟨cluster T p i,filter_subset _ _,mem_filter.mpr ⟨hi,rfl⟩,cp.le,?_⟩,
      ⟨cluster T q i,filter_subset _ _,mem_filter.mpr ⟨hi,rfl⟩,cq.le,?_⟩⟩
    · exact fun j m k t => (h₁ i (d₁ (r (sub hi)))).2 j (e₁ j m) k (e₁ k t)
    exact fun j m k t => (h₂ i (d₂ (r (sub hi)))).2 j (e₂ j m) k (e₂ k t)
  have a := Nat.mul_le_mul_left C (Nat.mul_le_mul_left N (card_le_card (image_mono f fe)))
  have j := Nat.mul_le_mul_left C low
  rw [Nat.mul_add,Nat.mul_add] at j
  have s₁ := (Nat.mul_le_mul_left L (card_le_card (image_mono p (r.trans d₁)))).trans y₁
  have s₂ := (Nat.mul_le_mul_left L (card_le_card (image_mono q (r.trans d₂)))).trans y₂
  unfold L at s₁ s₂
  rw [Nat.mul_assoc,Nat.mul_assoc] at s₁ s₂
  change E.card ≤ 2*(C*(N*(E.image f).card)) + _
  omega
end LooseRamsey.Cyc
