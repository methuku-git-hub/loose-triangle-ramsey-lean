module
public import LooseRamsey.Cycles
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Cyc
variable {V : Type} [Fintype V] [DecidableEq V] {J : Family V}
  {a b c d : V} {n m r : ℕ} {S T U e : Finset V}

def Only (S T : Finset V) (b : V) := ∀ v ∈ S, v ∈ T → v = b
lemma Only.flip (h : Only S T b) : Only T S b := fun v x y => h v y x
lemma Only.sub (h : Only S T b) (l : U ⊆ S) (k : e ⊆ T) : Only U e b :=
  fun v x y => h v (l x) (k y)

/-- A positive length loose path, recording every vertex of every edge. -/
inductive Route (J : Family V) : V → V → ℕ → Finset V → Prop
  | one {a b : V} {e : Finset V} (edge : e ∈ J) (ha : a ∈ e) (hb : b ∈ e) (ne : a ≠ b) :
      Route J a b 1 e
  | snoc {a b c : V} {n : ℕ} {S e : Finset V} (p : Route J a b n S)
      (edge : e ∈ J) (hb : b ∈ e) (hc : c ∈ e) (ne : b ≠ c) (single : Only S e b) :
      Route J a c (n+1) (S ∪ e)

namespace Route
lemma src (p : Route J a b n S) : a ∈ S := by
  induction p with
  | one _ h _ _ => exact h
  | snoc _ _ _ _ _ _ ih => exact mem_union_left _ ih

lemma dst (p : Route J a b n S) : b ∈ S := by
  cases p with
  | one _ _ h _ => exact h
  | snoc _ _ _ h _ _ => exact mem_union_right _ h

lemma ne (p : Route J a b n S) : a ≠ b := by
  cases p with
  | one _ _ _ h => exact h
  | snoc p _ _ h k f =>
    rintro rfl
    exact k (f _ p.src h).symm

lemma pos (p : Route J a b n S) : 0 < n := by cases p <;> omega

lemma size (p : Route J a b n S) (hr : ∀ e ∈ J, e.card ≤ r) : S.card ≤ n*r := by
  induction p with
  | one e _ _ _ => simpa using hr _ e
  | snoc _ h _ _ _ _ ih => rw [Nat.succ_mul];exact (card_union_le _ _).trans (Nat.add_le_add ih (hr _ h))

lemma join (p : Route J a b n S) (q : Route J b c m T) (single : Only S T b) :
    Route J a c (n+m) (S ∪ T) := by
  induction q with
  | one h x y z => exact p.snoc h x y z single
  | @snoc c d k T e q h x y z s ih =>
    rw [←union_assoc,←Nat.add_assoc]
    apply (ih (single.sub Subset.rfl subset_union_left)).snoc h x y z
    intro v hv he
    rcases mem_union.mp hv with l|l
    · have eq := single _ l (mem_union_right _ he)
      subst v
      exact s _ q.src he
    exact s _ l he

lemma rev (p : Route J a b n S) : Route J b a n S := by
  induction p with
  | one h x y z => exact .one h y x z.symm
  | snoc p h x y z s ih =>
    rw [Nat.add_comm,union_comm]
    exact (Route.one h y x z.symm).join ih s.flip

lemma tr (p : Route J a b n S) (q : Route J b c m T)
    (single : ∀ v ∈ S, v ∈ T → v = b) : Route J a c (n+m) (S ∪ T) :=
  p.join q single

lemma mono {J' : Family V} (p : Route J a b n S) (sub : J ⊆ J') : Route J' a b n S := by
  induction p with
  | one h x y z => exact .one (sub h) x y z
  | snoc p h x y z s ih => exact ih.snoc (sub h) x y z s

end Route

/-- Reserve a pair of endpoints. Every other vertex of the shape can be
used freely. The realizing edge must avoid any requested exterior vertices. -/
def Shape (H : Family V) (K : ℕ) (E : Finset V) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
    ∀ Z : Finset V, Z.card ≤ K → Disjoint E Z → ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ Disjoint e Z

variable {H : Family V} {K : ℕ}
lemma shapeEdge (h : e ∈ H) : Shape H K e := fun _ x _ y _ _ _ d => ⟨e,h,x,y,d⟩

lemma Route.lift (p : Route J a b n S)
    (hj : ∀ e ∈ J, e.card ≤ r ∧ Shape H K e)
    (hh : ∀ e ∈ H, e.card ≤ r) (Z : Finset V) (dis : Disjoint S Z)
    (cap : Z.card + n*r ≤ K) : ∃ T, Route H a b n T ∧ Disjoint T Z := by
  induction p generalizing Z with
  | @one y e h a b ne =>
    obtain ⟨f,hf,m,n,d⟩ := (hj _ h).2 _ a _ b ne Z (by omega) dis
    exact ⟨f,.one hf m n ne,d⟩
  | @snoc y z n S e p h a b ne one ih =>
    obtain ⟨ds,de⟩ := disjoint_union_left.mp dis
    have se : Disjoint S (e.erase y) := disjoint_left.mpr fun v hv he =>
      (mem_erase.mp he).1 (one _ hv (mem_erase.mp he).2)
    rw [Nat.succ_mul] at cap
    have ef := (card_le_card (erase_subset y e)).trans (hj _ h).1
    obtain ⟨T,q,dt⟩ := ih (Z ∪ e.erase y) (disjoint_union_right.mpr ⟨ds,se⟩)
      (by have := card_union_le Z (e.erase y); omega)
    obtain ⟨tz,te⟩ := disjoint_union_right.mp dt
    have et : Disjoint e (T.erase y) := disjoint_left.mpr fun v hv he =>
      disjoint_left.mp te (mem_erase.mp he).2 (mem_erase.mpr ⟨(mem_erase.mp he).1,hv⟩)
    have tc := (card_le_card (erase_subset y T)).trans (q.size hh)
    obtain ⟨f,hf,m,n',d⟩ := (hj _ h).2 _ a _ b ne (Z ∪ T.erase y)
      (by have := card_union_le Z (T.erase y);omega) (disjoint_union_right.mpr ⟨de,et⟩)
    obtain ⟨fz,ft⟩ := disjoint_union_right.mp d
    refine ⟨T ∪ f,q.snoc hf m n' ne ?_,disjoint_union_left.mpr ⟨tz,fz⟩⟩
    intro v hv he
    by_contra h
    exact disjoint_left.mp ft he (mem_erase.mpr ⟨h,hv⟩)

end LooseRamsey.Cyc
