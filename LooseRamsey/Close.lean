module
public import LooseRamsey.RouteCycle
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

def Ends (S T : Finset V) (a b : V) := ∀ v ∈ S, v ∈ T → v = a ∨ v = b

theorem Trace.close (p : Trace H a b n S) (len : 2 ≤ n) (ne : a ≠ b)
    (he : e ∈ H) (ha : a ∈ e) (hb : b ∈ e) (both : Ends S e a b) :
    HasLoose H (n+1) := by
  have fresh : e ∉ p.C := fun h => p.apart len
    (((p.start _ h).mp ha).symm.trans ((p.finish _ h).mp hb))
  have x : a ∉ p.X := fun h => (p.internal _ h).1 rfl
  have y : b ∉ p.X := fun h => (p.internal _ h).2 rfl
  let f := fun v => if v = a then e else if v = b then p.last else p.f v
  let g := fun v => if v = a then p.first else if v = b then e else p.g v
  have old (v) (h : v ∈ p.X) : f v = p.f v ∧ g v = p.g v := by
    simp [f,g,(p.internal _ h).1,(p.internal _ h).2]
  have f0 : f a = e := by simp [f]
  have g0 : g a = p.first := by simp [g]
  have f1 : f b = p.last := by simp [f,ne.symm]
  have g1 : g b = e := by simp [g,ne.symm]
  refine ⟨insert e p.C,insert a (insert b p.X),f,g,
    ⟨insert_subset he p.sub,by rw [card_insert_of_notMem fresh,p.length],
    by rw [card_insert_of_notMem (by simp [ne,x]),card_insert_of_notMem y,p.count],?_,?_⟩,?_⟩
  · intro v m
    rcases mem_insert.mp m with rfl|h
    · rw [f0,g0]
      exact ⟨mem_insert_self _ _,mem_insert_of_mem p.first_mem,
        fun k => fresh (k.symm ▸ p.first_mem),ha,(p.start _ p.first_mem).mpr rfl⟩
    rcases mem_insert.mp h with rfl|h
    · rw [f1,g1]
      exact ⟨mem_insert_of_mem p.last_mem,mem_insert_self _ _,
        fun k => fresh (k ▸ p.last_mem),(p.finish _ p.last_mem).mpr rfl,hb⟩
    rw [(old v h).1,(old v h).2]
    obtain ⟨m,u,k⟩ := p.link _ h
    exact ⟨mem_insert_of_mem m,mem_insert_of_mem u,k⟩
  · intro B sub non diff
    by_contra! h
    have cl := p.closed B fun v m => by
      simpa only [(old v m).1,(old v m).2] using
        h v (mem_insert_of_mem (mem_insert_of_mem m))
    have h0 : e ∈ B → p.first ∈ B := by simpa only [f0,g0] using h a (mem_insert_self _ _)
    have h1 : p.last ∈ B → e ∈ B := by
      simpa only [f1,g1] using h b (mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨d,hd⟩ := non
    have mem : e ∈ B := by
      rcases mem_insert.mp (sub hd) with eq|m
      · exact eq ▸ hd
      exact h1 (cl.2 _ m hd)
    exact diff (Subset.antisymm sub (insert_subset mem (cl.1 (h0 mem))))
  · intro d hd w hw dw v hv h
    rcases mem_insert.mp hd with eq|m <;> rcases mem_insert.mp hw with eq'|k
    · exact (dw (eq.trans eq'.symm)).elim
    · subst d
      rcases both v (p.support _ k h) hv with rfl|rfl
      · rw [f0,g0]
        exact ⟨mem_insert_self _ _,.inl ⟨rfl,((p.start _ k).mp h).symm⟩⟩
      rw [f1,g1]
      exact ⟨mem_insert_of_mem (mem_insert_self _ _),.inr ⟨((p.finish _ k).mp h).symm,rfl⟩⟩
    · subst w
      rcases both v (p.support _ m hv) h with rfl|rfl
      · rw [f0,g0]
        exact ⟨mem_insert_self _ _,.inr ⟨rfl,((p.start _ m).mp hv).symm⟩⟩
      rw [f1,g1]
      exact ⟨mem_insert_of_mem (mem_insert_self _ _),.inl ⟨((p.finish _ m).mp hv).symm,rfl⟩⟩
    obtain ⟨l,o⟩ := p.meet _ m _ k dw _ hv h
    rw [(old v l).1,(old v l).2]
    exact ⟨mem_insert_of_mem (mem_insert_of_mem l),o⟩

def NoCycle (J : Family V) (l : ℕ) :=
  ∀ ⦃a b n S e⦄, Route J a b n S → n+1 = l → e ∈ J → a ∈ e → b ∈ e → Ends S e a b → False

theorem noCycle (hl : 3 ≤ l) (avoid : ¬HasLoose H l)
    (hj : ∀ e ∈ J, e.card ≤ r ∧ Shape H (l*r) e) (hh : ∀ e ∈ H, e.card ≤ r) :
    NoCycle J l := by
  intro a b n S e p eq he ha hb both
  subst l
  have dis : Disjoint S (e \ {a,b}) := disjoint_left.mpr fun v hv h =>
    (mem_sdiff.mp h).2 (by simpa using both v hv (mem_sdiff.mp h).1)
  obtain ⟨T,q,h⟩ := p.lift hj hh (e \ {a,b}) dis (by
    rw [Nat.succ_mul,Nat.add_comm (e \ _).card]
    exact Nat.add_le_add_left ((card_le_card sdiff_subset).trans (hj _ he).1) _)
  have d : Disjoint e (T \ {a,b}) := disjoint_left.mpr fun v hv k =>
    disjoint_left.mp h (mem_sdiff.mp k).1 (mem_sdiff.mpr ⟨hv,(mem_sdiff.mp k).2⟩)
  obtain ⟨f,hf,fa,fb,u⟩ := (hj _ he).2 _ ha _ hb p.ne _ ((card_le_card sdiff_subset).trans
    ((q.size hh).trans (Nat.mul_le_mul_right _ (by omega)))) d
  apply avoid
  apply q.trace.some.close (by omega) p.ne hf fa fb
  intro v hv k
  by_contra m
  exact disjoint_left.mp u k (mem_sdiff.mpr ⟨hv,by simpa using m⟩)

theorem NoCycle.two (h : NoCycle J l) (p : Route J a b n S) (q : Route J a b m T)
    (_np : 2 ≤ n) (mq : 2 ≤ m) (eq : n+m = l) (dis : Ends S T a b) : False := by
  cases q with
  | one => omega
  | @snoc y z k B d q hd u v yz o =>
    have nz : b ∉ B := fun hz => yz (o _ hz v).symm
    have sn : Only S B a := fun w hw hb => (dis w hw (mem_union_left _ hb)).resolve_right
      (fun k => nz (k ▸ hb))
    refine h (p.rev.join q sn) (by omega) hd v u ?_
    intro w hw he
    rcases mem_union.mp hw with hm|hm
    · rcases dis w hm (mem_union_right _ he) with rfl|eq
      · exact (q.ne (o _ q.src he)).elim
      exact .inl eq
    exact .inr (o w hm he)
end LooseRamsey.Cyc
