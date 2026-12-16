module

public import LooseRamsey.Residues

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open Finset Real
open scoped Classical
noncomputable section
namespace Higher

/- Encoding edges of the auxiliary (r-1)-graph and block shifts. -/
variable {s d r : ℕ}
abbrev Ix (s d : ℕ) := W s d × U s d
abbrev I (r : ℕ) := Fin (r-1)
abbrev Color (s d r : ℕ) :=
  I r × (Fin d → Fin ((r+1)*s^2)) × Fin ((r*d+2)*s^4)
abbrev gamma (r d : ℕ) := (r-1)*(r+1)^d*(r*d+2)
abbrev mult (r d : ℕ) := 2*r*gamma r d + cost r
abbrev bound (s d r : ℕ) := mult r d * pop s d * s^4
abbrev number (s d : ℕ) := (pop s d)^2 * s^4
lemma cardIx : Fintype.card (Ix s d) = number s d := by
  rw [Fintype.card_prod,cardW,cardU]
  unfold number;ring
lemma cardC : Fintype.card (Color s d r) = gamma r d * pop s d * s^4 := by
  simp only [Color,I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_pow,gamma,pop]
  rw [←pow_mul, mul_comm 2 d, pow_mul]
  ring

def idx (j : Ix s d) : Seed d := ⟨X j.1.1,Y j.1,X j.2⟩
lemma xinj : Function.Injective (X (s:=s) (d:=d)) := by
  intro u v h
  funext i;apply Fin.ext
  exact_mod_cast (show ((u i).val:ℤ) = (v i).val from congrFun h i)
lemma winj {u v : W s d} (a : X u.1 = X v.1) (b : Y u = Y v) : u = v := by
  refine Prod.ext (xinj a) (Fin.ext ?_)
  unfold Y at b;exact_mod_cast b
lemma inj : Function.Injective (idx (s:=s) (d:=d)) := by
  intro u v h
  exact Prod.ext (winj (congrArg Seed.x h) (congrArg Seed.y h))
    (xinj (congrArg Seed.u h))

def pt (i : I r) : ℤ := i.val + 1
def horiz (c : Color s d r) : Vec d := fun k => (c.2.1 k).val - (s:ℤ)^2
def vert (c : Color s d r) : ℤ := c.2.2.val - (s:ℤ)^4
def mark (c : Color s d r) (u : W s d) : Label d :=
  shifted (pt c.1) (horiz c) (X u.1) (vert c) (Y u)

lemma inBox {w t a i n : ℕ} (hw : w < n) (ht : t < n)
    (ha : a ≤ n) (hi : i+1 ≤ r-1) :
    ∃ b : Fin ((r+1)*n), (b.val : ℤ) - n + t = (w:ℤ) + ((i:ℤ)+1)*a := by
  have h : (i+1)*a ≤ (r-1)*n := Nat.mul_le_mul hi ha
  have m := Nat.sub_mul r 1 n
  rw [one_mul] at m
  have h' : w+(i+1)*a+n-t < (r+1)*n := by
    have hn := Nat.le_mul_of_pos_left n (show 0 < r by omega)
    rw [add_mul r 1,one_mul]; omega
  refine ⟨⟨_,h'⟩,?_⟩
  simp only
  push_cast [show t ≤ w+(i+1)*a+n by omega]
  ring

lemma inHeight {w t a i n : ℕ} (hw : w < n) (ht : t < n)
    (ha : a ≤ d*n) (hi : i+1 ≤ r-1) :
    ∃ b : Fin ((r*d+2)*n), (b.val:ℤ) - n + t = (w:ℤ) + ((i:ℤ)+1)*a := by
  have h := Nat.mul_le_mul (show i+1 ≤ r by omega) ha
  rw [←mul_assoc] at h
  have h' : w+(i+1)*a+n-t < (r*d+2)*n := by rw [add_mul (r*d) 2];omega
  refine ⟨⟨_,h'⟩,?_⟩
  simp only
  push_cast [show t ≤ w+(i+1)*a+n by omega]
  ring

lemma tickets (j : Ix s d) (i : I r) (w : W s d) :
    ∃ c : Color s d r, c.1=i ∧ Inc (idx j) (mark c w) := by
  have hor (k : Fin d) := inBox (j.1.1 k).isLt (w.1 k).isLt (j.2 k).isLt.le i.isLt
  choose x ex using hor
  let a := ∑ k, (j.2 k).val^2
  have aa : a ≤ d*s^4 := by
    apply (sum_le_sum (s:=univ) (fun k _ => Nat.pow_le_pow_left (j.2 k).isLt.le 2)).trans
    simp [←pow_mul]
  obtain ⟨y,ey⟩ := inHeight j.1.2.isLt w.2.isLt aa i.isLt
  have h : norm2 (X j.2) = (a:ℤ) := by simp [a,norm2,X]
  refine ⟨(i,x,y),rfl,fun k => ?_,?_⟩
  · dsimp [mark,shifted,pt,horiz,idx,X]
    simpa using ex k
  · dsimp [mark,shifted,pt,vert,idx,Y]
    rw [h];simpa using ey

def ticket (j : Ix s d) (i : I r) (w : W s d) : Color s d r :=
  (tickets j i w).choose
theorem right (j : Ix s d) (i : I r) (w : W s d) :
    (ticket j i w).1=i ∧ Inc (idx j) (mark (ticket j i w) w) := (tickets j i w).choose_spec
theorem ticket_inj (j : Ix s d) (i : I r) : Function.Injective (ticket j i) := by
  intro v w h
  have a := (right j i v).2
  rw [h] at a
  have b := (right j i w).2
  apply winj
  · funext k;exact add_left_cancel ((a.1 k).trans (b.1 k).symm)
  · exact add_left_cancel (a.2.trans b.2.symm)
end Higher
