module

public import ArbitraryMonodromy.BarAssembly

/-! Pullback of a system to each representable. Boundary extension
is preserved. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

namespace System

variable (D : System S) {T : Shape} (u : T.Hom S)
    {a : S.obj p} {b : S.obj q} {c : S.obj r}

def along : System T where
  obj x := D.obj (u.app _ x)
  res f e := D.res f ((u.natural _ f).symm.trans (congrArg (u.app _) e))
  self _ _ _ := D.self _ _ _
  comp _ _ _ _ _ _ _ := D.comp _ _ _ _ _ _ _

def cast {a a' : S.obj p} (h : a=a') (x : D.V a n) : D.V a' n := h ▸ x

lemma cast_pull {s s' : S.obj p} {t t' : S.obj q} (ha : s=s') (hb : t=t')
    {f : Ord q p} (e : S.face s f = t) (h : S.face s' f = t') (x : D.V s n) :
    D.pull h (D.cast ha x) = D.cast hb (D.pull e x) := by
  cases ha; cases hb; rfl

lemma cast_inj {a a' : S.obj p} (h : a=a') {x y : D.V a n}
    (e : D.cast h x = D.cast h y) : x=y := by cases h; exact e

lemma reindex_extend (he : D.Extend) : (D.along u).Extend := by
  intro p s n v hv
  let w : D.Boundary (u.app p s) n :=
    fun q h f => D.cast (u.natural s f) (v q h f)
  have hw : D.Matches w := by
    intro q h f r k g d e
    unfold w
    have ee := (T.face_comp s f d).trans (congrArg (T.face s) e)
    have ef := (u.natural (T.face s f) d).symm.trans (congrArg (u.app r) ee)
    exact (D.cast_pull (u.natural s f) (u.natural s g) ef
      ((S.face_comp _ _ _).trans (congrArg (S.face _) e)) (v q h f)).trans
      (congrArg (D.cast (u.natural s g)) (hv q h f r k g d e))
  obtain ⟨x,hx⟩ := he _ n w hw
  refine ⟨x,?_⟩
  intro q h f
  apply D.cast_inj (u.natural s f)
  have E := D.cast_pull (rfl : u.app p s = u.app p s) (u.natural s f)
    (u.natural s f).symm rfl x
  exact E.symm.trans (hx q h f)

def delta (a : S.obj p) := D.along (S.cell a)

lemma inDelta (a : S.obj p) (v : D.Boundary a n) (hv : D.Matches v) :
    (D.delta a).Full (n:=n) (p:=p) (fun q h f => v q h f) := by
  intro q h r k f g d e
  exact hv q h f r k g d e

lemma ofDelta (a : S.obj p) (v : (D.delta a).Values n) (hv : (D.delta a).Coherent v) :
    D.Matches (a:=a) (n:=n) (fun q _ f => v q f) := by
  intro q h f r k g d e
  exact hv q r f g d e

end System
end Monodromy.PL.Bar
