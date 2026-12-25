module

public import ArbitraryMonodromy.SingularSemi
public import ArbitraryMonodromy.LiftData

@[expose] public section

/-! The restriction from the topological pullback to the simplicial lifts. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {p : ℕ} (π : C(Y,X)) (s : Simplex X p)
    (V : ModuleCat.{u} k)

def semi : Semi.{w} where
  obj n := Lift π s n
  face a i := a.face (omitAt _ i)
  twice a i j h := by rw [face_face,face_face,two_faces _ i j h]
  large a i h := by rw [Semi.omit_large _ i h]

def inclusion : Semi.Map (semi π s) (Semi.singular (Fib.Over π s)) where
  app a := Lift.incl a
  face a i := (incl_face a (omitAt _ i)).symm

def theory : Semi.Theory V (semi π s) (D k π s) where
  ev _ := LinearEquiv.refl _ _
  d x a := d_apply (V := V) x a

def restrictCycles (n : ℕ) :
    (Singular.D k (Fib.Over π s)).cycles n (constant _ V) →ₗ[k]
      (D k π s).cycles n (constant Unit V) :=
  (theory π s V).cycles (Semi.classicalTheory _ V) (inclusion π s) n

def restrict (n : ℕ) : Ordinary V (Fib.Over π s) n →ₗ[k] H π s V n :=
  (theory π s V).induce (Semi.classicalTheory _ V) (inclusion π s) n

lemma restrict_toH {n : ℕ} (x : (Singular.D k (Fib.Over π s)).cycles n (constant _ V)) :
    restrict π s V n ((Singular.D k (Fib.Over π s)).toH n _ x) =
      (D k π s).toH n _ (restrictCycles π s V n x) := rfl

lemma restrictCycles_apply {n : ℕ} (x : (Singular.D k (Fib.Over π s)).cycles n (constant _ V))
    (a : Lift π s n) : (restrictCycles π s V n x).val a = x.val a.incl := rfl

end Monodromy.Singular.Lift
