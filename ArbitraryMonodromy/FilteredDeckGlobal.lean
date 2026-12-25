module

public import ArbitraryMonodromy.FilteredDeckSystem

@[expose] public section

/-! Gluing all the local assignments. A simplex of the total space
has a preferred presentation over its projected simplex, with ordinal
the identity. Coherence equates every other presentation to this one. -/

noncomputable section
namespace Monodromy.PL.Bar
open Shape
variable {S T : Shape} {p q r n : ℕ}

namespace Glue

def top (π : T.Hom S) (x : T.obj p) : (Fibre π (π.app p x)).obj p :=
  ⟨(OrderHom.id,x),(S.face_id _).symm⟩

lemma at_lift (π : T.Hom S) {v : (liftSystem π).Values n} (h : (liftSystem π).Coherent v)
    {a : S.obj p} (x : (Fibre π a).obj q) :
    ((Fibre π a).evaluate x).map n (v p a) =
      ((Fibre π (π.app q x.val.2)).evaluate (top π x.val.2)).map n
        (v q (π.app q x.val.2)) :=
  congrArg (((Fibre π (π.app q x.val.2)).evaluate (top π x.val.2)).map n)
    (h p q a _ x.val.1 x.property.symm)

lemma at_base (S : Shape) {v : (baseSystem S).Values n} (h : (baseSystem S).Coherent v)
    {a : S.obj p} (f : Ord q p) :
    ((standard p).evaluate f).map n (v p a) =
      ((standard q).evaluate OrderHom.id).map n (v q (S.face a f)) :=
  congrArg (((standard q).evaluate OrderHom.id).map n) (h p q a _ f rfl)

end Glue

open Glue

theorem lift_inj (π : T.Hom S) {x y : T.forms.obj n}
    (h : ∀ p (a : S.obj p), (Fibre.snd π a).pull.map n x = (Fibre.snd π a).pull.map n y) :
    x = y := by
  apply Subtype.ext
  funext p t
  exact congrArg (((Fibre π (π.app p t)).evaluate (top π t)).map n) (h p (π.app p t))

theorem base_inj (S : Shape) {x y : S.forms.obj n}
    (h : ∀ p (a : S.obj p), (S.cell a).pull.map n x = (S.cell a).pull.map n y) : x = y := by
  apply Subtype.ext
  funext p a
  have e : x.val p (S.face a OrderHom.id) = y.val p (S.face a OrderHom.id) :=
    congrArg (((standard p).evaluate OrderHom.id).map n) (h p a)
  rwa [S.face_id] at e

theorem lift_surj (π : T.Hom S) {v : (liftSystem π).Values n} (h : (liftSystem π).Coherent v) :
    ∃ x : T.forms.obj n, ∀ p (a : S.obj p), (Fibre.snd π a).pull.map n x = v p a := by
  let x (p : ℕ) (t : T.obj p) :=
    ((Fibre π (π.app p t)).evaluate (top π t)).map n (v p (π.app p t))
  have hx : x ∈ (DGA.diagram Cylinder.cone).deckForms T n := by
    intro p q f t
    exact (evaluate_face (top π t) f n (v p (π.app p t))).trans
      (at_lift π h ((Fibre π _).face (top π t) f.toOrderHom))
  refine ⟨⟨x,hx⟩,fun p a => ?_⟩
  apply Subtype.ext
  funext q z
  exact (at_lift π h z).symm

theorem base_surj (S : Shape) {v : (baseSystem S).Values n} (h : (baseSystem S).Coherent v) :
    ∃ x : S.forms.obj n, ∀ p (a : S.obj p), (S.cell a).pull.map n x = v p a := by
  let x (p : ℕ) (a : S.obj p) :=
    ((standard p).evaluate OrderHom.id).map n (v p a)
  have hx : x ∈ (DGA.diagram Cylinder.cone).deckForms S n := by
    intro p q f a
    exact (evaluate_face (A:=standard p) OrderHom.id f n (v p a)).trans
      (at_base S h (a:=a) f.toOrderHom)
  refine ⟨⟨x,hx⟩,fun p a => ?_⟩
  apply Subtype.ext
  funext q z
  exact (at_base S h (a:=a) z).symm

end Monodromy.PL.Bar
