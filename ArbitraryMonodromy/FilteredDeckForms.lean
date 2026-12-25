module

public import ArbitraryMonodromy.FilteredDeckSections
public import ArbitraryMonodromy.PolynomialForms

@[expose] public section

/-! The functor of compatible rational forms on simplicial sets.
Compatibility uses all injections. Degenerate simplices have their own
assignments, just as in the unnormalized cochain complex. -/

noncomputable section
namespace Monodromy.PL.Shape

open DGA
variable (A : Shape)

def constantUnit : (diagram Cylinder.cone).deckForms A 0 :=
  ⟨fun p _ => (DGA.stage Cylinder.cone p).unit,fun f _ => (DGA.restrict Cylinder.cone f).map_unit⟩

def forms : DGA ℚ where
  obj n := ModuleCat.of ℚ ((diagram Cylinder.cone).deckForms A n)
  d := (diagram Cylinder.cone).deckD A
  dd i x := Subtype.ext (funext fun p => funext fun s =>
    (DGA.stage Cylinder.cone p).dd i (x.val p s))
  unit := constantUnit A
  closed := Subtype.ext (funext fun p => funext fun _ => (DGA.stage Cylinder.cone p).closed)
  mul := (product Cylinder.cone).deckTimes A
  one_mul i x := Subtype.ext (funext fun p => funext fun s =>
    (DGA.stage Cylinder.cone p).one_mul i (x.val p s))
  mul_one i x := Subtype.ext (funext fun p => funext fun s =>
    (DGA.stage Cylinder.cone p).mul_one i (x.val p s))
  comm i j x y := Subtype.ext (funext fun p => funext fun s =>
    (DGA.stage Cylinder.cone p).comm i j (x.val p s) (y.val p s))
  assoc i j l x y z := Subtype.ext (funext fun p => funext fun s =>
    (DGA.stage Cylinder.cone p).assoc i j l (x.val p s) (y.val p s) (z.val p s))
  leibniz _ _ := (product Cylinder.cone).deckLeibniz_forms A


variable {A} {B C : Shape} {p q : ℕ}

def evaluate (A : Shape) (s : A.obj p) : A.forms.Hom (DGA.stage Cylinder.cone p) where
  map _ := {
    toFun x := x.val p s
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

lemma evaluate_face (s : A.obj p) (f : Face q p) (n : ℕ) (x : A.forms.obj n) :
    (DGA.restrict Cylinder.cone f).map n ((A.evaluate s).map n x) =
      (A.evaluate (A.face s f.toOrderHom)).map n x :=
  x.property f s

namespace Hom

def pull (f : A.Hom B) : B.forms.Hom A.forms where
  map _ := {
    toFun x := ⟨fun p s => x.val p (f.app p s),by
      intro p q g s
      exact (x.property g (f.app p s)).trans (congrArg (x.val q) (f.natural s g.toOrderHom).symm)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

lemma pull_evaluate (f : A.Hom B) (s : A.obj p) (n : ℕ) (x : B.forms.obj n) :
    (A.evaluate s).map n (f.pull.map n x) = (B.evaluate (f.app p s)).map n x := rfl

lemma pull_id (A : Shape) : (Hom.id A).pull = DGA.Hom.id A.forms := rfl

lemma pull_comp (f : B.Hom C) (g : A.Hom B) :
    (f.comp g).pull = g.pull.comp f.pull := rfl

end Hom

lemma singular_forms (X : Type) [TopologicalSpace X] :
    (singular X).forms = rationalForms X := rfl

lemma ofMap_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    (ofMap f).pull = DGA.pull Cylinder.cone f := rfl

end Monodromy.PL.Shape
