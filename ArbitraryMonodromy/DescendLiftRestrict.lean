module

public import ArbitraryMonodromy.DescendLiftMap
public import ArbitraryMonodromy.DescendUCTTransport
public import ArbitraryMonodromy.SingularLiftMap

@[expose] public section

/-! The restriction from singular cohomology over a simplex to the
simplicial lifts respects coefficient change, subdivision by simplex
operators and the Alexander–Whitney product. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m p : ℕ}
    (π : C(Y,X)) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (V : ModuleCat.{u} k) (n : ℕ)


open Fib Fib.Bundle

lemma incl_sub (x : Lift π (s.comp (onDelta f)) n) :
    (sub f x).incl = (restrictAlong π s (onDelta f)).comp x.incl := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (onDelta (f.comp x.θ) t,x.σ t) = _
  rw [onDelta_comp]
  rfl

lemma restrict_subH (x : Ordinary V (Over π s) n) :
    subH π s f V n (restrict π s V n x) =
      restrict π (s.comp (onDelta f)) V n (induce V (restrictAlong π s (onDelta f)) n x) := by
  obtain ⟨z,rfl⟩ := (Singular.D k _).onto n (constant _ V) x
  rw [restrict_toH,subH_toH,induce_toH,restrict_toH]
  apply congrArg ((D k π _).toH _ _)
  apply Subtype.ext
  funext a
  let x : Simplex (Fib.Over π s) n → V := z.val
  exact congrArg x (incl_sub π s f n a)

variable {V} {W U : ModuleCat.{u} k}

lemma restrict_hom (g : V →ₗ[k] W) (x : Ordinary V (Over π s) n) :
    hom π s n g (restrict π s V n x) =
      restrict π s W n (UCT.hom (Over π s) n g x) := by
  obtain ⟨z,rfl⟩ := (Singular.D k _).onto n (constant _ V) x
  rfl

lemma restrict_cup {i j : ℕ} (B : V →ₗ[k] W →ₗ[k] U)
    (x : Ordinary V (Over π s) i) (y : Ordinary W (Over π s) j) :
    cup π s B (restrict π s V i x) (restrict π s W j y) =
      restrict π s U (i+j) (UCT.cup B x y) := by
  obtain ⟨x,rfl⟩ := (Singular.D k _).onto i (constant _ V) x
  obtain ⟨y,rfl⟩ := (Singular.D k _).onto j (constant _ W) y
  rw [restrict_toH,restrict_toH,cup,UCT.cup,CochainData.natCup_toH,
    CochainData.natCup_toH,restrict_toH]
  apply congrArg ((D k π s).toH _ _)
  apply Subtype.ext
  funext a
  let l := SimplexData.front (show i+j=i+j from rfl)
  let r := SimplexData.back (show i+j=i+j from rfl)
  change B (x.val (a.face l).incl) (y.val (a.face r).incl) =
    B (x.val (a.incl.comp (onDelta l))) (y.val (a.incl.comp (onDelta r)))
  rw [incl_face,incl_face]

end Monodromy.Singular.Lift
