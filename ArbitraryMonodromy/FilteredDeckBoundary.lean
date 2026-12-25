module

public import ArbitraryMonodromy.FilteredDeckChart
public import ArbitraryMonodromy.FilteredDeckUnion

@[expose] public section

/-! Boundary extension for the base and lifted systems. A simplex of
the boundary can belong to several lower-dimensional charts. We first
check chart independence, including chart maps that are not injective,
then apply the extension theorem on the union of the charts. -/

noncomputable section
namespace Monodromy.PL.Bar
open Shape
variable {S T : Shape} {p m n : ℕ}

namespace Boundary

structure Index (p : ℕ) where
  q : ℕ
  lt : q < p
  f : Ord q p

theorem base_consistent (S : Shape) {a : S.obj p} (v : (baseSystem S).Boundary a n)
    (h : (baseSystem S).Matches v) (i j : Index p)
    (x : Ord m i.q) (y : Ord m j.q) (e : i.f.comp x = j.f.comp y) :
    ((standard i.q).evaluate x).map n (v i.q i.lt i.f) =
      ((standard j.q).evaluate y).map n (v j.q j.lt j.f) := by
  let z (c : Chart (i.f.comp x)) :=
    ((standard c.q).evaluate c.u).map n (v c.q c.lt c.f)
  refine Chart.connected z ?_ ⟨i.q,i.lt,i.f,x,rfl⟩ ⟨j.q,j.lt,j.f,y,e.symm⟩
  intro b c d hd he
  have eq := h b.q b.lt b.f c.q c.lt c.f d hd
  refine Eq.trans ?_ (congrArg (((standard c.q).evaluate c.u).map n) eq)
  exact congrArg (fun u => ((standard b.q).evaluate u).map n (v b.q b.lt b.f)) he.symm

def liftCell (π : T.Hom S) {a : S.obj p} {θ : Ord m p} {t : T.obj m}
    (ht : π.app m t = S.face a θ) (c : Chart θ) : (Fibre π (S.face a c.f)).obj m :=
  ⟨(c.u,t),ht.trans ((congrArg (S.face a) c.eqn.symm).trans
    (S.face_comp a c.f c.u).symm)⟩

theorem lift_consistent (π : T.Hom S) {a : S.obj p} (v : (liftSystem π).Boundary a n)
    (h : (liftSystem π).Matches v) (i j : Index p)
    (x : (Fibre π (S.face a i.f)).obj m) (y : (Fibre π (S.face a j.f)).obj m)
    (e : (Fibre.sub π a i.f).app m x = (Fibre.sub π a j.f).app m y) :
    ((Fibre π (S.face a i.f)).evaluate x).map n (v i.q i.lt i.f) =
      ((Fibre π (S.face a j.f)).evaluate y).map n (v j.q j.lt j.f) := by
  let θ := i.f.comp x.val.1
  have eθ : j.f.comp y.val.1 = θ := congrArg (fun u => u.val.1) e.symm
  have et : x.val.2 = y.val.2 := congrArg (fun u => u.val.2) e
  have ht : π.app m x.val.2 = S.face a θ := x.property.trans (S.face_comp a i.f x.val.1)
  let z (c : Chart θ) :=
    ((Fibre π (S.face a c.f)).evaluate (liftCell π ht c)).map n (v c.q c.lt c.f)
  let b₀ : Chart θ := ⟨i.q,i.lt,i.f,x.val.1,rfl⟩
  let c₀ : Chart θ := ⟨j.q,j.lt,j.f,y.val.1,eθ⟩
  refine (Chart.connected z ?_ b₀ c₀).trans ?_
  · intro b c d hd he
    have eq := h b.q b.lt b.f c.q c.lt c.f d hd
    refine Eq.trans ?_ (congrArg (((Fibre π _).evaluate (liftCell π ht c)).map n) eq)
    exact congrArg (fun u => ((Fibre π (S.face a b.f)).evaluate u).map n (v b.q b.lt b.f))
      (Subtype.ext (Prod.ext he.symm rfl))
  · exact congrArg (fun u => ((Fibre π (S.face a j.f)).evaluate u).map n (v j.q j.lt j.f))
      (Subtype.ext (Prod.ext rfl et))

end Boundary

theorem base_extend (S : Shape) : (baseSystem S).Extend := by
  intro p a n v h
  obtain ⟨z,hz⟩ := Shape.glue (B:=fun i : Boundary.Index p => standard i.q)
    (fun i => restrict i.f) (fun i => v i.q i.lt i.f)
    (fun i j m x y e => Boundary.base_consistent S v h i j x y e)
  exact ⟨z,fun q hq f => hz ⟨q,hq,f⟩⟩

theorem lift_extend (π : T.Hom S) : (liftSystem π).Extend := by
  intro p a n v h
  obtain ⟨z,hz⟩ := Shape.glue (B:=fun i : Boundary.Index p => Fibre π (S.face a i.f))
    (fun i => Fibre.sub π a i.f) (fun i => v i.q i.lt i.f)
    (fun i j m x y e => Boundary.lift_consistent π v h i j x y e)
  exact ⟨z,fun q hq f => hz ⟨q,hq,f⟩⟩

end Monodromy.PL.Bar
