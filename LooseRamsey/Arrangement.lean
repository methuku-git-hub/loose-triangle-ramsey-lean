module

public import LooseRamsey.Lower

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

open Finset
namespace Higher
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℤ

def norm2 (u : Vec d) : ℤ := ∑ i, (u i)^2

namespace Axis
/-- A label has a part, a horizontal vector and a height. -/
structure Label (d : ℕ) where
  part : ℤ
  x : Vec d
  y : ℤ

/-- Starting vector (x,y) and direction with parameter u. -/
structure Seed (d : ℕ) where
  x : Vec d
  y : ℤ
  u : Vec d

def Inc (f : Seed d) (l : Label d) : Prop :=
  (∀ i, l.x i = f.x i + l.part * f.u i) ∧ l.y = f.y + l.part * norm2 f.u

lemma same_start {f g : Seed d} {a : Label d} (ha : Inc f a)
    (hg : Inc g a) (hu : f.u = g.u) : f = g := by
  have hx : f.x = g.x := by
    funext i
    have h := (ha.1 i).symm.trans (hg.1 i)
    rw [hu] at h
    exact add_right_cancel h
  have hy : f.y = g.y := by
    have h := ha.2.symm.trans hg.2
    rw [hu] at h
    exact add_right_cancel h
  cases f
  cases g
  simp_all only

lemma first_diff {f : Seed d} {a b : Label d} (ha : Inc f a) (hb : Inc f b) (i : Fin d) :
    a.x i - b.x i = (a.part - b.part) * f.u i := by
  rw [ha.1 i,hb.1 i]
  ring

lemma last_diff {f : Seed d} {a b : Label d} (ha : Inc f a) (hb : Inc f b) :
    a.y - b.y = (a.part - b.part) * norm2 f.u := by
  rw [ha.2,hb.2]
  ring

theorem linear {f g : Seed d} {a b : Label d} (ab : a.part ≠ b.part)
    (ha : Inc f a) (hb : Inc f b) (ga : Inc g a) (gb : Inc g b) : f = g := by
  apply same_start ha ga
  funext i
  exact mul_left_cancel₀ (sub_ne_zero.mpr ab)
    ((first_diff ha hb i).symm.trans (first_diff ga gb i))

/-- The signed identity works for any order of the three parts. -/
theorem strict {a b : ℤ} {u v w : Vec d} (aa : a ≠ 0) (bb : b ≠ 0)
    (hv : ∀ i, a*u i + b*v i = (a+b)*w i)
    (hq : a*norm2 u + b*norm2 v = (a+b)*norm2 w) : u = v := by
  have h : (a*b) * (∑ i, (u i - v i)^2) = 0 := by
    calc
      _ = (a+b)*(a*norm2 u+b*norm2 v) - (a+b)^2*norm2 w := by
        unfold norm2
        simp only [mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [←mul_pow, ←hv i]
        ring
      _ = 0 := by rw [hq]; ring
  have h0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero aa bb)
  have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - v i))).mp h0
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h1 i (mem_univ i)))

theorem common_seed {f g h : Seed d} {a b c : Label d}
    (ab : a.part ≠ b.part) (bc : b.part ≠ c.part) (ac : a.part ≠ c.part)
    (fa : Inc f a) (fb : Inc f b) (gb : Inc g b)
    (gc : Inc g c) (hc : Inc h c) (ha : Inc h a) : f = g ∧ g = h := by
  have hu : f.u = g.u := by
    apply strict (w := h.u) (sub_ne_zero.mpr ab) (sub_ne_zero.mpr bc)
    · intro i
      rw [← first_diff fa fb i, ← first_diff gb gc i, sub_add_sub_cancel, sub_add_sub_cancel,
        first_diff ha hc i]
    · rw [← last_diff fa fb, ← last_diff gb gc, sub_add_sub_cancel, sub_add_sub_cancel,
        last_diff ha hc]
  have eq := same_start fb gb hu
  subst f
  exact ⟨rfl,linear ac fa gc ha hc⟩

end Axis

/-- A color and two vector-height pairs, one for each axis. -/
structure Label (d : ℕ) where
  part : ℤ
  x : Bool → Vec d
  y : Bool → ℤ
def Label.axis (a : Label d) (i : Bool) : Axis.Label d := ⟨a.part,a.x i,a.y i⟩
abbrev Seed (d : ℕ) := Bool → Axis.Seed d
def Inc (f : Seed d) (a : Label d) := ∀ i, Axis.Inc (f i) (a.axis i)

theorem linear {f g : Seed d} {a b : Label d} (ab : a.part ≠ b.part)
    (ha : Inc f a) (hb : Inc f b) (ga : Inc g a) (gb : Inc g b) : f = g :=
  funext fun i => Axis.linear (a:=a.axis i) (b:=b.axis i) ab (ha i) (hb i) (ga i) (gb i)

theorem common_seed {f g h : Seed d} {a b c : Label d}
    (ab : a.part ≠ b.part) (bc : b.part ≠ c.part) (ac : a.part ≠ c.part)
    (fa : Inc f a) (fb : Inc f b) (gb : Inc g b)
    (gc : Inc g c) (hc : Inc h c) (ha : Inc h a) : f = g ∧ g = h := by
  have same (i : Bool) := Axis.common_seed (a:=a.axis i) (b:=b.axis i) (c:=c.axis i)
    ab bc ac (fa i) (fb i) (gb i) (gc i) (hc i) (ha i)
  exact ⟨funext fun i => (same i).1,funext fun i => (same i).2⟩

structure Separated (a b : Label d) (i : Bool) : Prop where
  part : a.part = b.part
  x : a.x i = b.x i
  y : a.y i ≠ b.y i

/-- In a common row the first directions agree, forcing equality of
first heights. The same calculation in a column uses the other axis. -/
theorem no_shared {f g : Seed d} {a b c : Label d} {i : Bool}
    (se : Separated a b i) (diff : a.part ≠ c.part)
    (fa : Inc f a) (fc : Inc f c) (gb : Inc g b) (gc : Inc g c) : False := by
  have u : (f i).u = (g i).u := by
    funext j
    apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
    have l := Axis.first_diff (fa i) (fc i) j
    have r := Axis.first_diff (gb i) (gc i) j
    simp only [Label.axis,←se.part,←se.x] at l r
    exact l.symm.trans r
  have eq := Axis.same_start (fc i) (gc i) u
  have bg := gb i
  rw [← eq] at bg
  have y := Axis.last_diff (fa i) bg
  simp only [Label.axis,se.part,sub_self,zero_mul] at y
  exact se.y (sub_eq_zero.mp y)

end Higher

/- Affine lines with directions (1,a,a^2) over an arbitrary field. -/
namespace Directions
variable {K : Type} [Field K]

abbrev Point (K : Type) := K × K × K
abbrev Line (K : Type) := K × K × K

/-- A line with slope a and intercepts b,c consists of
(t, b + at, c + a^2 t) for t in K. -/
def On (l : Line K) (p : Point K) : Prop :=
  p.2.1 = l.2.1 + l.1*p.1 ∧ p.2.2 = l.2.2 + l.1^2*p.1

lemma fst_ne {l : Line K} {x y : Point K} (hx : On l x) (hy : On l y)
    (hne : x ≠ y) : x.1 ≠ y.1 := by
  intro h
  exact hne (Prod.ext h (Prod.ext (by rw [hx.1,hy.1,h]) (by rw [hx.2,hy.2,h])))

lemma same {l m : Line K} {x : Point K} (hl : On l x) (hm : On m x)
    (ha : l.1 = m.1) : l=m := by
  refine Prod.ext ha (Prod.ext ?_ ?_)
  · have h := hl.1.symm.trans hm.1
    rw [ha] at h
    exact add_right_cancel h
  · have h := hl.2.symm.trans hm.2
    rw [ha] at h
    exact add_right_cancel h

lemma directions {a b c u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h0 : u+v+w = 0) (h1 : a*u + b*v + c*w = 0)
    (h2 : a^2*u + b^2*v + c^2*w = 0) : a=b ∧ b=c := by
  have part : (a-b)*(a-c)*u = 0 := by
    calc
      _ = (a^2*u+b^2*v+c^2*w)-(b+c)*(a*u+b*v+c*w)+b*c*(u+v+w) := by ring
      _ = 0 := by rw [h0,h1,h2]; ring
  have eq := (mul_eq_zero.mp part).resolve_right hu
  rcases mul_eq_zero.mp eq with hab | hac
  · have ab := sub_eq_zero.mp hab
    have h : (c-b)*w = 0 := by
      calc
        _ = a*u+b*v+c*w-b*(u+v+w) := by rw [ab]; ring
        _ = 0 := by rw [h0,h1]; ring
    exact ⟨ab, (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw)).symm⟩
  · have ac := sub_eq_zero.mp hac
    have h : (b-a)*v = 0 := by
      calc
        _ = a*u+b*v+c*w-a*(u+v+w) := by rw [ac]; ring
        _ = 0 := by rw [h0,h1]; ring
    have ba := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv)
    exact ⟨ba.symm,ba.trans ac⟩

/-- A projected triangle on three distinct points lies on one base line.
The statement also handles the case of two coinciding lines. -/
theorem common_line {l m n : Line K} {x y z : Point K}
    (lx : On l x) (ly : On l y) (my : On m y)
    (mz : On m z) (nz : On n z) (nx : On n x)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : l=m ∧ m=n := by
  have h1 : l.1*(x.1-y.1)+m.1*(y.1-z.1)+n.1*(z.1-x.1) = 0 := by
    calc
      _ = ((l.2.1+l.1*x.1)-(l.2.1+l.1*y.1)) +
          ((m.2.1+m.1*y.1)-(m.2.1+m.1*z.1)) +
          ((n.2.1+n.1*z.1)-(n.2.1+n.1*x.1)) := by ring
      _ = 0 := by rw [← lx.1,← ly.1,← my.1,← mz.1,← nz.1,← nx.1]; ring
  have h2 : l.1^2*(x.1-y.1)+m.1^2*(y.1-z.1)+n.1^2*(z.1-x.1) = 0 := by
    calc
      _ = ((l.2.2+l.1^2*x.1)-(l.2.2+l.1^2*y.1)) +
          ((m.2.2+m.1^2*y.1)-(m.2.2+m.1^2*z.1)) +
          ((n.2.2+n.1^2*z.1)-(n.2.2+n.1^2*x.1)) := by ring
      _ = 0 := by rw [← lx.2,← ly.2,← my.2,← mz.2,← nz.2,← nx.2]; ring
  obtain ⟨lm,mn⟩ := directions (sub_ne_zero.mpr (fst_ne lx ly xy))
    (sub_ne_zero.mpr (fst_ne my mz yz)) (sub_ne_zero.mpr (fst_ne nz nx zx))
    (by ring) h1 h2
  exact ⟨same ly my lm,same mz nz mn⟩

theorem two_points {l m : Line K} {x y : Point K}
    (lx : On l x) (ly : On l y) (mx : On m x) (my : On m y)
    (xy : x ≠ y) : l=m := by
  apply same lx mx
  apply mul_right_cancel₀ (sub_ne_zero.mpr (fst_ne lx ly xy))
  calc
    _ = (l.2.1 + l.1*x.1) - (l.2.1 + l.1*y.1) := by ring
    _ = (m.2.1 + m.1*x.1) - (m.2.1 + m.1*y.1) := by rw [←lx.1,←ly.1,←mx.1,←my.1]
    _ = _ := by ring
end Directions

/- Combinatorial assembly for a fixed set of internal edges, centers and
translations. No estimate on the number of independent sets is assumed
or proved here. -/
open Directions
namespace Higher
variable {V K : Type} [Field K] {d : ℕ} {e f g : Set V}

def Loose (e f g : Set V) : Prop :=
  (∃ x, e ∩ f = {x}) ∧ (∃ y, f ∩ g = {y}) ∧ (∃ z, g ∩ e = {z}) ∧ e ∩ f ∩ g = ∅

lemma Loose.rot (h : Loose e f g) : Loose f g e := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  rw [Set.inter_comm _ e,←Set.inter_assoc]
  exact h.2.2.2

structure Meet (e f g : Set V) where
  x : V
  y : V
  z : V
  xe : x ∈ e
  xf : x ∈ f
  yf : y ∈ f
  yg : y ∈ g
  zg : z ∈ g
  ze : z ∈ e
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  no : ∀ w, w ∈ e → w ∈ f → w ∈ g → False

def Meet.rot (T : Meet e f g) : Meet f g e :=
  ⟨T.y,T.z,T.x,T.yf,T.yg,T.zg,T.ze,T.xe,T.xf,T.yz,T.zx,T.xy,
    fun w a b c => T.no w c a b⟩

lemma meet_of_loose (t : Loose e f g) : Nonempty (Meet e f g) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,he⟩ := t
  have a : x ∈ e ∩ f := by rw [hx]; simp
  have b : y ∈ f ∩ g := by rw [hy]; simp
  have c : z ∈ g ∩ e := by rw [hz]; simp
  have no : ∀ w, w ∈ e → w ∈ f → w ∈ g → False := by
    intro w we wf wg
    have h : w ∈ e ∩ f ∩ g := ⟨⟨we,wf⟩,wg⟩
    rw [he] at h
    exact h
  have xy : x ≠ y := by rintro rfl; exact no x a.1 a.2 b.2
  have yz : y ≠ z := by rintro rfl; exact no y c.2 b.1 b.2
  have zx : z ≠ x := by rintro rfl; exact no z c.2 a.2 c.1
  exact ⟨⟨x,y,z,a.1,a.2,b.1,b.2,c.1,c.2,xy,yz,zx,no⟩⟩

/-- Each line has one vertex for each center index, with distinct projections.
The leaf predicate is constant on each fiber. Values of lab at centers
and in unused fibers are irrelevant. -/
structure Placement (K V : Type) (d : ℕ) [Field K] where
  π : V → Point K
  internal : Set V → Prop
  inside : ∀ {e}, internal e → ∀ {x y}, x ∈ e → y ∈ e → π x = π y
  free : ∀ e f g, internal e → internal f → internal g → ¬Loose e f g
  center : Line K → Seed d → V
  valid : Line K → Seed d → Prop
  unique : ∀ l s t, valid l s → valid l t → π (center l s) = π (center l t) → s=t
  leaf : Line K → Point K → Prop
  lab : Line K → V → Label d
  compatible : ∀ {e}, internal e → ∀ {x y}, x ∈ e → y ∈ e → x ≠ y →
    ∀ l, leaf l (π x) → ∃ i, Separated (lab l x) (lab l y) i

namespace Placement
variable (A : Placement K V d)

structure Placed (l : Line K) (s : Seed d) (e : Set V) : Prop where
  ok : A.valid l s
  line : ∀ {v}, v ∈ e → On l (A.π v)
  transv : ∀ {v w}, v ∈ e → w ∈ e → v ≠ w → A.π v ≠ A.π w
  mem : A.center l s ∈ e
  which : ∀ {v}, v ∈ e → (A.leaf l (A.π v) ↔ v ≠ A.center l s)
  mark : ∀ {v}, v ∈ e → A.leaf l (A.π v) → Inc s (A.lab l v)
  parts : ∀ {v w}, v ∈ e → w ∈ e → v ≠ w → A.leaf l (A.π v) → A.leaf l (A.π w) →
    (A.lab l v).part ≠ (A.lab l w).part

def Outer (e : Set V) := ∃ l s, A.Placed l s e
def Edge (e : Set V) := A.internal e ∨ A.Outer e

variable {A} {l : Line K} {s t u : Seed d}

lemma Placed.apex (E : A.Placed l s e) {v} (hv : v ∈ e)
    (h : ¬A.leaf l (A.π v)) : v = A.center l s := by
  by_contra hn
  exact h ((E.which hv).mpr hn)

lemma first_center (T : Meet e f g) (E : A.Placed l s e)
    (F : A.Placed l t f) (G : A.Placed l u g)
    (h : ¬A.leaf l (A.π T.x)) : False := by
  have hx := E.apex T.xe h
  have hxf := F.apex T.xf h
  have eq := A.unique l s t E.ok F.ok (congrArg A.π (hx.symm.trans hxf))
  subst t
  have hy := (F.which T.yf).mpr (fun he => T.xy (hx.trans he.symm))
  have hz := (E.which T.ze).mpr (fun he => T.zx (he.trans hx.symm))
  have eq2 := linear (G.parts T.yg T.zg T.yz hy hz) (F.mark T.yf hy)
    (E.mark T.ze hz) (G.mark T.yg hy) (G.mark T.zg hz)
  subst u
  exact T.no _ E.mem F.mem G.mem

lemma same_line (T : Meet e f g) (E : A.Placed l s e)
    (F : A.Placed l t f) (G : A.Placed l u g) : False := by
  by_cases hx : A.leaf l (A.π T.x)
  case neg => exact first_center T E F G hx
  by_cases hy : A.leaf l (A.π T.y)
  case neg => exact first_center T.rot F G E hy
  by_cases hz : A.leaf l (A.π T.z)
  case neg => exact first_center T.rot.rot G E F hz
  obtain ⟨eq1,eq2⟩ := common_seed (F.parts T.xf T.yf T.xy hx hy)
    (G.parts T.yg T.zg T.yz hy hz) (E.parts T.xe T.ze T.zx.symm hx hz)
    (F.mark T.xf hx) (F.mark T.yf hy) (G.mark T.yg hy)
    (G.mark T.zg hz) (E.mark T.ze hz) (E.mark T.xe hx)
  subst t
  subst u
  exact T.no _ E.mem F.mem G.mem

lemma all_outer (E : A.Outer e) (F : A.Outer f) (G : A.Outer g)
    (h : Loose e f g) : False := by
  obtain ⟨T⟩ := meet_of_loose h
  obtain ⟨l,s,E⟩ := E
  obtain ⟨m,t,F⟩ := F
  obtain ⟨n,u,G⟩ := G
  obtain ⟨eq1,eq2⟩ := common_line (F.line T.xf) (F.line T.yf)
    (G.line T.yg) (G.line T.zg) (E.line T.ze) (E.line T.xe)
    (F.transv T.xf T.yf T.xy) (G.transv T.yg T.zg T.yz) (E.transv T.ze T.xe T.zx)
  subst n
  subst m
  exact same_line T E F G

lemma one_internal (E : A.internal e) (F : A.Outer f) (G : A.Outer g)
    (h : Loose e f g) : False := by
  obtain ⟨T⟩ := meet_of_loose h
  obtain ⟨l,s,F⟩ := F
  obtain ⟨m,t,G⟩ := G
  have pr := A.inside E T.xe T.ze
  have hmx : On m (A.π T.x) := by rw [pr]; exact G.line T.zg
  have eq := two_points (F.line T.xf) (F.line T.yf) hmx (G.line T.yg)
    (F.transv T.xf T.yf T.xy)
  subst m
  have hx : A.leaf l (A.π T.x) := by
    by_contra hn
    have hnz : ¬ A.leaf l (A.π T.z) := by rwa [←pr]
    have xf := F.apex T.xf hn
    have zg := G.apex T.zg hnz
    have he : A.π (A.center l s) = A.π (A.center l t) := by rw [←xf,←zg,pr]
    have hst := A.unique l s t F.ok G.ok he
    subst t
    exact T.zx (zg.trans xf.symm)
  have hz : A.leaf l (A.π T.z) := by rwa [←pr]
  obtain ⟨i,se⟩ := A.compatible E T.xe T.ze T.zx.symm l hx
  have xf := F.mark T.xf hx
  have zg := G.mark T.zg hz
  by_cases hy : A.leaf l (A.π T.y)
  · exact no_shared se (F.parts T.xf T.yf T.xy hx hy)
      xf (F.mark T.yf hy) zg (G.mark T.yg hy)
  · have fy := F.apex T.yf hy
    have gy := G.apex T.yg hy
    have hst := A.unique l s t F.ok G.ok (congrArg A.π (fy.symm.trans gy))
    subst t
    apply se.y
    have h := Axis.last_diff (xf i) (zg i)
    simp only [Label.axis,se.part,sub_self,zero_mul] at h
    exact sub_eq_zero.mp h

lemma two_internal (E : A.internal e) (F : A.internal f) (G : A.Outer g)
    (h : Loose e f g) : False := by
  obtain ⟨T⟩ := meet_of_loose h
  obtain ⟨l,u,G⟩ := G
  exact G.transv T.yg T.zg T.yz ((A.inside F T.yf T.xf).trans (A.inside E T.xe T.ze))

theorem triangle_free (A : Placement K V d) :
    ∀ e f g, A.Edge e → A.Edge f → A.Edge g → ¬ Loose e f g := by
  intro e f g E F G h
  rcases E with E|E <;> rcases F with F|F <;> rcases G with G|G
  · exact A.free e f g E F G h
  · exact two_internal E F G h
  · exact two_internal G E F h.rot.rot
  · exact one_internal E F G h
  · exact two_internal F G E h.rot
  · exact one_internal F G E h.rot
  · exact one_internal G E F h.rot.rot
  · exact all_outer E F G h

end Placement
end Higher
