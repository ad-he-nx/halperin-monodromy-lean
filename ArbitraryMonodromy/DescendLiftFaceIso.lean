module

public import ArbitraryMonodromy.DescendLiftNatural
public import ArbitraryMonodromy.FilteredFaces
public import ArbitraryMonodromy.LiftView

@[expose] public section

/-! Face restriction is an isomorphism. Pulling that comparison back
to the original first vertex gives the inverse transport formula. -/

noncomputable section
namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe u v w z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


variable [∀ x, FiniteDimensional k (A x)] (ha : Lift.Agreement k π) {p m : ℕ}

include M ha in
theorem faceIso (V : ModuleCat.{u} k) : Lift.FaceIso π V :=
  fun s i _ n => M.subH_bijective ha s (SimplexData.omitAt _ i) V n

lemma liftEquiv_reverse (L : System k X) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (n : ℕ)
    (u : Lift.H π s (L.obj (Lift.stalk s)) n) :
    (((M.toFibre h).row L n).map (edge s (onDelta f (first m)) (first p))).hom
      (M.liftEquiv h ha L (s.comp (onDelta f)) n
        (Lift.hom π _ n (L.map (edge s (first p) (onDelta f (first m)))).hom
          (Lift.subH π s f _ n u))) = M.liftEquiv h ha L s n u := by
  let R := (M.toFibre h).row L n
  have e := M.liftEquiv_sub h ha L s f n u
  rw [e,← LinearMap.comp_apply,← ModuleCat.hom_comp,← R.map_comp,
    edge_trans,edge_refl,R.map_id,ModuleCat.hom_id,LinearMap.id_apply]

end Monodromy.Singular.Fib.Bundle
