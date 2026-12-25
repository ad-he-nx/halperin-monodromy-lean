module

public import ArbitraryMonodromy.BarCorrection

/-! Transport of the first obstruction. Only the two-dimensional
simplices and the restriction maps to vertices enter here. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

namespace System

variable (D : System S) {a : S.obj p} {v w : S.obj 0}

abbrev left : Ord 0 1 := omitAt 0 1
abbrev right : Ord 0 1 := omitAt 0 0
abbrev head (p : ℕ) : Ord 0 p := OrderHom.const _ 0

def line (f : Ord 0 p) : Ord 1 p where
  toFun i := if i=0 then 0 else f 0
  monotone' := by
    intro i j h
    dsimp only
    by_cases hi : i=0
    · simp [hi]
    · have hj : j ≠ 0 := fun e => hi (le_antisymm (h.trans_eq e) (Fin.zero_le _))
      simp [hi,hj]

lemma line_left (f : Ord 0 p) : (line f).comp left = head p := by
  apply OrderHom.ext
  funext i
  have : i = 0 := by omega
  subst i
  rfl

lemma line_right (f : Ord 0 p) : (line f).comp right = f := by
  apply OrderHom.ext
  funext i
  have : i = 0 := by omega
  subst i
  rfl

def Vertices := ∀ {p : ℕ} (a : S.obj p) (f : Ord 0 p),
  (D.res f (show S.face a f = _ from rfl)).Good

namespace Vertices
variable {D} (h : D.Vertices)

lemma good (h : D.Vertices) {f : Ord 0 p} (e : S.face a f = v) : (D.res f e).Good := by
  subst v
  exact h a f

include h in
lemma equal {f : Ord 0 p} (e : S.face a f = v) {x y : D.V a n}
    (dx : (D.obj a).d n x = 0) (dy : (D.obj a).d n y = 0)
    (b : (D.obj v).bd (D.pull e x - D.pull e y)) : (D.obj a).bd (x-y) :=
  (h.good e).quasi.inj n _ (by rw [map_sub,dx,dy,sub_zero])
    (by rw [map_sub]; exact b)

end Vertices

def Carries (c : S.obj 1) (e : S.face c left = v) (d : S.face c right = w)
    (x : D.V v n) (y : D.V w n) :=
  ∃ z, (D.obj c).d n z = 0 ∧ (D.obj v).bd (D.pull e z - x) ∧ (D.obj w).bd (D.pull d z - y)

variable {D} (h : D.Vertices)

include h in
lemma triangle {u : S.obj 0} (x : D.V u n)
    (a b c : S.obj 1) (e : S.face a left = u) (f : S.face b left = u)
    (g : S.face a right = v) (k : S.face b right = w)
    (l : S.face c left = v) (r : S.face c right = w)
    {y : D.V a n} {z : D.V b n} (dy : (D.obj a).d n y = 0)
    (dz : (D.obj b).d n z = 0) (ey : D.pull e y = x) (ez : D.pull f z = x)
    (t : S.obj 2) (ha : S.face t (omitAt 1 2) = a)
    (hb : S.face t (omitAt 1 1) = b) (hc : S.face t (omitAt 1 0) = c) :
    D.Carries c l r (D.pull g y) (D.pull k z) := by
  have da : (D.obj u).d n (D.pull e y) = 0 := (D.res left e).closed dy
  rw [ey] at da
  obtain ⟨m,dm,em⟩ := (h.good (compose ha e)).closed_lift x da
  have ea : D.pull e (D.pull ha m) = D.pull e y :=
    (D.twice ha e (compose ha e) rfl _).trans (em.trans ey.symm)
  have eb : D.pull f (D.pull hb m) = D.pull f z :=
    (D.twice hb f (compose ha e) (by apply OrderHom.ext; funext i; have : i = 0 := (by omega); subst i; rfl) _).trans (em.trans ez.symm)
  have ba := h.equal e ((D.res _ ha).closed dm) dy
    (by rw [ea,sub_self]; exact Cx.bd_zero _ _)
  have bb := h.equal f ((D.res _ hb).closed dm) dz
    (by rw [eb,sub_self]; exact Cx.bd_zero _ _)
  refine ⟨D.pull hc m,(D.res _ hc).closed dm,?_,?_⟩
  · have hh := (D.res _ g).boundary ba
    rw [map_sub] at hh
    have eq := (D.twice hc l (compose ha g) (by apply OrderHom.ext; funext i; have : i = 0 := (by omega); subst i; rfl) m).trans
      (D.twice ha g (compose ha g) rfl m).symm
    rw [eq]
    exact hh
  · have hh := (D.res _ k).boundary bb
    rw [map_sub] at hh
    have eq := (D.twice hc r (compose hb k) (by apply OrderHom.ext; funext i; have : i = 0 := (by omega); subst i; rfl) m).trans
      (D.twice hb k (compose hb k) rfl m).symm
    rw [eq]
    exact hh

def Consistent (D : System S) (z : D.Layer n 0) :=
  ∀ c : S.obj 1, ∀ v w (l : S.face c left = v) (r : S.face c right = w),
    D.Carries c l r (z v) (z w)

def Represents (D : System S) (z : D.Layer n 0) (x : D.V a n) :=
  (D.obj a).d n x = 0 ∧ ∀ (f : Ord 0 p) (v) (e : S.face a f = v),
    (D.obj v).bd (D.pull e x - z v)

include h in
lemma represent {z : D.Layer n 0} (hz : D.Consistent z)
    (dz : ∀ v, (D.obj v).d n (z v) = 0) (a : S.obj p) :
    ∃ x : D.V a n, D.Represents z x := by
  obtain ⟨x,dx,ex⟩ := (h a (head p)).closed_lift _ (dz _)
  refine ⟨x,dx,?_⟩
  intro f v e
  have l : S.face (S.face a (line f)) left = S.face a (head p) := by
    rw [S.face_comp,line_left]
  have r : S.face (S.face a (line f)) right = v := by rw [S.face_comp,line_right,e]
  obtain ⟨y,dy,byl,byr⟩ := hz _ _ _ l r
  let d : S.face a (line f) = S.face a (line f) := rfl
  have eq := (D.twice d l (show S.face a (head p) = _ from rfl) (line_left f) x).trans ex
  have b := h.equal l dy ((D.res _ d).closed dx) (by rw [eq]; exact byl)
  have br := (D.res right r).boundary b
  rw [map_sub] at br
  have hh := (D.obj v).bd_sub byr br
  change (D.obj v).bd (D.pull r y - z v - (D.pull r y - D.pull r (D.pull d x))) at hh
  rw [D.twice d r e (line_right f),sub_sub_sub_cancel_left] at hh
  exact hh

end System
end Monodromy.PL.Bar
