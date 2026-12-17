module
public import LooseRamsey.Cycles
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Girth
variable {V : Type} [Fintype V] [DecidableEq V] {k d n : ℕ}

/-- A periodic walk that never immediately reverses an edge. -/
structure Round {A : Type} (E : A → A → Prop) (f : ℕ → A) (d : ℕ) : Prop where
  length : 2 < d
  adj : ∀ i, E (f i) (f (i+1))
  ne : ∀ i, f i ≠ f (i+2)
  period : ∀ i, f (i+d) = f i

lemma Round.shift {A : Type} {E : A → A → Prop} {f : ℕ → A} (h : Round E f d) (j : ℕ) :
    Round E (fun i => f (j+i)) d :=
  ⟨h.length,fun i => by simpa only [Nat.add_assoc] using h.adj (j+i),
   fun i => by simpa only [Nat.add_assoc] using h.ne (j+i),
   fun i => by simpa only [Nat.add_assoc] using h.period (j+i)⟩

lemma periodize {E : V → V → Prop} (f : ℕ → V) (loop : ∀ v, ¬ E v v)
    (adj : ∀ i, E (f i) (f (i+1))) (nb : ∀ i, f i ≠ f (i+2))
    (S : Finset V) (mem : ∀ i, f i ∈ S) :
    ∃ w d, d ≤ S.card ∧ Round E w d := by
  have ex : ∃ d, 0 < d ∧ d ≤ S.card ∧ ∃ i, f (i+d) = f i := by
    obtain ⟨x,hx,y,hy,n,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (S.card+1)) (t := S) (f := f) (by simp) (fun i _ => mem i)
    simp only [mem_range] at hx hy
    rcases lt_or_gt_of_ne n with l|g
    · exact ⟨y-x,by omega,by omega,x,by rwa [Nat.add_sub_of_le l.le,eq_comm]⟩
    exact ⟨x-y,by omega,by omega,y,by rwa [Nat.add_sub_of_le g.le]⟩
  let d := Nat.find ex
  obtain ⟨pd,sd,i,eq⟩ := Nat.find_spec ex
  change 0 < d at pd
  change d ≤ S.card at sd
  change f (i+d) = f i at eq
  have big : 2 < d := by
    by_contra! p
    rcases (show d = 1 ∨ d = 2 by omega) with h|h
    · rw [h] at eq
      exact loop _ (eq ▸ adj i : E (f i) (f i))
    rw [h] at eq
    exact nb i eq.symm
  let w := fun j => f (i + (j%d))
  have next (j) : w (j+1) = f (i+(j%d)+1) := by
    have t := Nat.mod_lt j pd
    unfold w
    rw [←Nat.mod_add_mod]
    by_cases h : j%d+1 = d
    · rw [Nat.add_assoc,h,Nat.mod_self,Nat.add_zero,eq]
    rw [Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  refine ⟨w,d,sd,⟨big,?_,?_,?_⟩⟩
  · intro j
    rw [next]
    exact adj _
  · intro j h
    rw [show j+2 = j+1+1 by omega,next (j+1),←Nat.mod_add_mod] at h
    have t := Nat.mod_lt j pd
    by_cases last : j%d+1 = d
    · rw [last,Nat.mod_self,Nat.add_zero] at h
      have z : d ≤ d-2 := Nat.find_min' ex
        ⟨by omega,by omega,i+1,by rw [show i+1+(d-2)=i+(j%d) by omega];exact h⟩
      omega
    rw [Nat.mod_eq_of_lt (by omega : j%d+1 < d)] at h
    exact nb (i+(j%d)) (by simpa only [w,Nat.add_assoc] using h)
  · intro j
    simp [w]

theorem small (G : V → Finset V) (loop : ∀ v, v ∉ G v)
    (sym : ∀ v w, w ∈ G v ↔ v ∈ G w)
    (no : ∀ f d, d ≤ k → Round (fun v w => w ∈ G v) f d → False) :
    GirthAbove G k := by
  refine ⟨loop,sym,?_⟩
  intro S ne card
  by_contra! h
  have pick (x y : ↥S) : ∃ z : ↥S, z.val ∈ G y.val ∧ x.val ≠ z.val := by
    obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (h _ y.property)
    by_cases p : x.val = a
    · exact ⟨⟨b,(mem_inter.mp hb).2⟩,(mem_inter.mp hb).1,p.symm ▸ n⟩
    exact ⟨⟨a,(mem_inter.mp ha).2⟩,(mem_inter.mp ha).1,p⟩
  choose go g using pick
  let x : ↥S := ⟨ne.choose,ne.choose_spec⟩
  let p : ℕ → ↥S × ↥S := Nat.rec (x,x) (fun _ t => (t.2,go t.1 t.2))
  let w : ℕ → V := fun i => (p i).2.val
  have adj (i) : w (i+1) ∈ G (w i) := (g (p i).1 (p i).2).1
  have nb (i) : w i ≠ w (i+2) := (g (p (i+1)).1 (p (i+1)).2).2
  obtain ⟨f,d,sd,t⟩ := periodize w (E:=fun v w => w ∈ G v) loop adj nb S (fun i => (p i).2.property)
  exact no _ _ (sd.trans card) t
end LooseRamsey.Girth
