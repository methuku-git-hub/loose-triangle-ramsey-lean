module
public import LooseRamsey.Route
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J H : Family V}
  {a b c : V} {n m r l : ℕ} {S T U e : Finset V}

/-- The internal junctions form a directed path on the edges. A set
closed under the internal arcs contains a suffix whenever it meets the path. -/
structure Trace (H : Family V) (x y : V) (n : ℕ) (S : Finset V) where
  C : Family V
  X : Finset V
  f : V → Finset V
  g : V → Finset V
  first : Finset V
  last : Finset V
  first_mem : first ∈ C
  last_mem : last ∈ C
  apart : 2 ≤ n → first ≠ last
  start : ∀ e ∈ C, x ∈ e ↔ e = first
  finish : ∀ e ∈ C, y ∈ e ↔ e = last
  sub : C ⊆ H
  support : ∀ e ∈ C, e ⊆ S
  length : C.card = n
  count : X.card+1 = n
  internal : ∀ v ∈ X, v ≠ x ∧ v ≠ y
  link : ∀ v ∈ X, f v ∈ C ∧ g v ∈ C ∧ f v ≠ g v ∧ v ∈ f v ∧ v ∈ g v
  meet : ∀ e ∈ C, ∀ d ∈ C, e ≠ d → ∀ v ∈ e, v ∈ d →
    v ∈ X ∧ ((f v = e ∧ g v = d) ∨ (f v = d ∧ g v = e))
  closed : ∀ B : Family V, (∀ v ∈ X, f v ∈ B → g v ∈ B) →
    (first ∈ B → C ⊆ B) ∧ (∀ e ∈ C, e ∈ B → last ∈ B)

def Trace.single (he : e ∈ H) (ha : a ∈ e) (hb : b ∈ e) : Trace H a b 1 e where
  C := {e}
  X := ∅
  f := fun _ => e
  g := fun _ => e
  first := e
  last := e
  first_mem := mem_singleton_self _
  last_mem := mem_singleton_self _
  apart := by omega
  start := by simp [ha]
  finish := by simp [hb]
  sub := singleton_subset_iff.mpr he
  support := by simp
  length := card_singleton _
  count := by simp
  internal := by simp
  link := by simp
  meet := by simp
  closed := by simp

def Trace.add (p : Trace H a b n S) (ab : a ≠ b)
    (he : e ∈ H) (hb : b ∈ e) (hc : c ∈ e) (ne : b ≠ c) (one : Only S e b) :
    Trace H a c (n+1) (S ∪ e) := by
  have out : c ∉ S := fun h => ne (one _ h hc).symm
  have fresh (d) (hd : d ∈ p.C) : d ≠ e :=
    fun h => out (p.support _ hd (show c ∈ d from h.symm ▸ hc))
  have fb : b ∉ p.X := fun h => (p.internal _ h).2 rfl
  have last : b ∈ p.last := (p.finish _ p.last_mem).mpr rfl
  have notmem : e ∉ p.C := fun h => fresh _ h rfl
  refine ⟨insert e p.C,insert b p.X,(fun v => if v = b then p.last else p.f v),
    (fun v => if v = b then e else p.g v),p.first,e,mem_insert_of_mem p.first_mem,
    mem_insert_self _ _,fun _ => fresh _ p.first_mem,?_,?_,insert_subset he p.sub,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|h
    · have h : a ∉ d := fun m => ab (one _ (p.support _ p.first_mem
        ((p.start _ p.first_mem).mpr rfl)) m)
      simp [h,(fresh _ p.first_mem).symm]
    exact p.start _ h
  · intro d hd
    rcases mem_insert.mp hd with rfl|h
    · simp [hc]
    exact iff_of_false (fun k => out (p.support _ h k)) (fresh _ h)
  · intro d hd
    rcases mem_insert.mp hd with rfl|h
    · exact subset_union_right
    exact (p.support _ h).trans subset_union_left
  · rw [card_insert_of_notMem notmem,p.length]
  · rw [card_insert_of_notMem fb,p.count]
  · intro v m
    rcases mem_insert.mp m with rfl|h
    · exact ⟨ab.symm,ne⟩
    have k := p.link v h
    exact ⟨(p.internal v h).1,fun eq => out (eq ▸ p.support _ k.1 k.2.2.2.1)⟩
  · intro v m
    rcases mem_insert.mp m with rfl|h
    · simp only [ite_true]
      exact ⟨mem_insert_of_mem p.last_mem,mem_insert_self _ _,fresh _ p.last_mem,last,hb⟩
    simp only [ite_eq_right (p.internal _ h).2]
    obtain ⟨u,v',rest⟩ := p.link v h
    exact ⟨mem_insert_of_mem u,mem_insert_of_mem v',rest⟩
  · intro d hd w hw dw v hv h
    rcases mem_insert.mp hd with rfl|m <;> rcases mem_insert.mp hw with rfl|k
    · exact (dw rfl).elim
    · have eq := one _ (p.support _ k h) hv
      subst v
      simp [(p.finish _ k).mp h]
    · have eq := one _ (p.support _ m hv) h
      subst v
      simp [(p.finish _ m).mp hv]
    obtain ⟨l,o⟩ := p.meet _ m _ k dw _ hv h
    simp only [ite_eq_right (p.internal _ l).2]
    exact ⟨mem_insert_of_mem l,o⟩
  · intro B h
    have old := p.closed B (fun v m => by
      simpa only [ite_eq_right (p.internal _ m).2] using h v (mem_insert_of_mem m))
    have ext : p.last ∈ B → e ∈ B := by simpa using h b (mem_insert_self _ _)
    constructor
    · intro h
      exact insert_subset (ext (old.1 h p.last_mem)) (old.1 h)
    · intro d hd db
      rcases mem_insert.mp hd with rfl|m
      · exact db
      exact ext (old.2 _ m db)

theorem Route.trace (p : Route H a b n S) : Nonempty (Trace H a b n S) := by
  induction p with
  | one he x y _ => exact ⟨Trace.single he x y⟩
  | snoc p h x y z s ih => exact ⟨ih.some.add p.ne h x y z s⟩
end LooseRamsey.Cyc
