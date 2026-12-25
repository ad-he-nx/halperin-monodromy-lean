module

public import ArbitraryMonodromy.SingularDGADiagram
public import ArbitraryMonodromy.FilteredForms

@[expose] public section

/-! The commutative differential graded algebra of forms on a space.
Its underlying cochain complex and product are exactly the ones used
in the semisimplicial comparison. -/

noncomputable section
namespace Monodromy.PL.DGA
open Singular
variable {k : Type} [Field k] (cone : ∀ B : DGA k, B.Cone)
variable (X : Type) [TopologicalSpace X]

def constantUnit : (diagram cone).forms X 0 :=
  ⟨fun p _ => (stage cone p).unit,fun f _ => (restrict cone f).map_unit⟩

def forms : DGA k where
  obj n := ModuleCat.of k ((diagram cone).forms X n)
  d := (diagram cone).D X
  dd i x := Subtype.ext (funext fun p => funext fun s =>
    (stage cone p).dd i (x.val p s))
  unit := constantUnit cone X
  closed := Subtype.ext (funext fun p => funext fun _ => (stage cone p).closed)
  mul := (product cone).times X
  one_mul i x := Subtype.ext (funext fun p => funext fun s =>
    (stage cone p).one_mul i (x.val p s))
  mul_one i x := Subtype.ext (funext fun p => funext fun s =>
    (stage cone p).mul_one i (x.val p s))
  comm i j x y := Subtype.ext (funext fun p => funext fun s =>
    (stage cone p).comm i j (x.val p s) (y.val p s))
  assoc i j l x y z := Subtype.ext (funext fun p => funext fun s =>
    (stage cone p).assoc i j l (x.val p s) (y.val p s) (z.val p s))
  leibniz _ _ := (product cone).leibniz_forms X

variable {X} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p q : ℕ}

def evaluate (s : Simplex X p) : (forms cone X).Hom (stage cone p) where
  map _ := {
    toFun x := x.val p s
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

lemma evaluate_face (s : Simplex X p) (f : Face q p) (n : ℕ) (x : (forms cone X).obj n) :
    (restrict cone f).map n ((evaluate cone s).map n x) =
      (evaluate cone (s.comp (onDelta f.toOrderHom))).map n x :=
  x.property f s

def pull (f : C(X,Y)) : (forms cone Y).Hom (forms cone X) where
  map _ := {
    toFun x := ⟨fun p s => x.val p (f.comp s),fun g s => x.property g (f.comp s)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

lemma pull_evaluate (f : C(X,Y)) (s : Simplex X p) (n : ℕ) (x : (forms cone Y).obj n) :
    (evaluate cone s).map n ((pull cone f).map n x) =
      (evaluate cone (f.comp s)).map n x := rfl

lemma pull_id (n : ℕ) (x : (forms cone X).obj n) :
    (pull cone (ContinuousMap.id X)).map n x = x := rfl

lemma pull_comp (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) (x : (forms cone Z).obj n) :
    (pull cone (g.comp f)).map n x = (pull cone f).map n ((pull cone g).map n x) := rfl

end Monodromy.PL.DGA
