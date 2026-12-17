module
public import LooseRamsey.Walk
public import LooseRamsey.FlagCode
public import LooseRamsey.Word
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Finset
open scoped Classical
noncomputable section
namespace LooseRamsey.Girth
variable {V : Type} [Fintype V] [DecidableEq V] {k d n : ℕ}

variable {F : Type} [Field F] {u : ℕ}
open LooseRamsey.Girth.Flag

def Inc (v w : Node F k u) : Prop :=
  ∃ P : Flag F, (P.L k u = v ∧ P.R k u = w) ∨ (P.L k u = w ∧ P.R k u = v)

lemma Inc.flip {v w : Node F k u} (h : Inc v w) : Inc w v := by
  obtain ⟨P,g⟩ := h
  exact ⟨P,g.symm⟩

lemma Inc.not_self {v : Node F k u} (h : Inc v v) : False := by
  obtain ⟨P,g⟩ := h
  exact P.LR k u P (g.elim (fun s => s.1.trans s.2.symm) (fun s => s.1.trans s.2.symm))

lemma follow {P : Flag F} {w : Node F k u} (h : Inc (P.L k u) w) :
    ∃ Q : Flag F, P.L k u = Q.L k u ∧ Q.R k u = w := by
  obtain ⟨Q,h|h⟩ := h
  · exact ⟨Q,h.1.symm,h.2⟩
  exact (P.LR k u Q h.2.symm).elim

lemma back {P : Flag F} {w : Node F k u} (h : Inc (P.R k u) w) :
    ∃ Q : Flag F, P.R k u = Q.R k u ∧ Q.L k u = w := by
  obtain ⟨Q,h|h⟩ := h
  · exact (Q.LR k u P h.1).elim
  exact ⟨Q,h.2.symm,h.1⟩

lemma walk {f : ℕ → Node F k u} {P : Flag F}
    (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1) (h : Round Inc f d)
    (a : P.L k u = f 0) (b : P.R k u = f 1) (m : ℕ) :
    ∃ Q : Flag F, Q.L k u = f (2*m) ∧ Q.R k u = f (2*m+1) ∧ (P.rel Q).Growth m := by
  induction m with
  | zero => exact ⟨P,a,b,by rw [rel_self];exact start⟩
  | succ m ih =>
    obtain ⟨Q,x,y,g⟩ := ih
    obtain ⟨M,sm,eq⟩ := back (P:=Q) (k:=k) (u:=u) (w:=f (2*m+2)) (by rw [y];exact h.adj _)
    obtain ⟨t,nt,et⟩ := nextL hk ku uk sm
      (fun z => h.ne _ (x.symm.trans (z.trans eq)))
    have st := et.trans eq
    obtain ⟨N,sn,en⟩ := follow (P:=Q.dn t) (k:=k) (u:=u) (w:=f (2*m+3))
      (by rw [st];exact h.adj _)
    obtain ⟨s,ns,es⟩ := nextR hk ku uk sn (fun z =>
      h.ne (2*m+1) (y.symm.trans (by rw [Rds] at z;exact z.trans en)))
    rw [Nat.mul_succ]
    exact ⟨(Q.dn t).up s,by rw [Lus];exact st,es.trans en,
      by rw [rel_up,rel_dn];exact g.step nt ns⟩

theorem long (hk : 0 < k) (ku : k ≤ u) (uk : u ≤ k+1)
    {f : ℕ → Node F k u} (h : Round Inc f d) (le : d ≤ 2*(k+u)) : False := by
  have orient : ∃ g : ℕ → Node F k u, Round Inc g d ∧
      ∃ P : Flag F, P.L k u = g 0 ∧ P.R k u = g 1 := by
    obtain ⟨P,a|a⟩ := h.adj 0
    · exact ⟨f,h,P,a⟩
    obtain ⟨Q,r,s⟩ := follow (P:=P) (k:=k) (u:=u) (w:=f 2) (by rw [a.1];exact h.adj 1)
    exact ⟨_,h.shift 1,Q,r.symm.trans a.1,s⟩
  obtain ⟨g,b,P,x,y⟩ := orient
  let m := d/2
  obtain ⟨Q,q,t,z⟩ := walk hk ku uk b x y m
  have j := b.period 0
  rw [zero_add] at j
  have even : 2*m = d := by
    by_contra n
    have ee : 2*m+1=d := by unfold m at *;omega
    exact P.LR k u Q (x.trans ((ee ▸ t : Q.R k u = g d).trans j).symm)
  rw [even] at q t
  have r := b.period 1
  rw [Nat.add_comm 1] at r
  have same' := same ku (x.trans (q.trans j).symm) (y.trans (t.trans r).symm)
  exact z.noReturn (by have := b.length;omega) (by omega) ku uk (P.return_rel Q same' ku uk)
end LooseRamsey.Girth
