module

public import ArbitraryMonodromy.DescendLiftEquiv

@[expose] public section

/-! The lift comparison is compatible with the coefficient functor,
cup products, and transport to the first vertex of any face. -/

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

theorem liftEquiv_natural (f : L ⟶ L') (s : Simplex X p) (n : ℕ)
    (u : Lift.H π s (L.obj ⟨s (first p)⟩) n) :
    M.liftEquiv h ha L' s n (Lift.hom π s n (f.app ⟨s (first p)⟩).hom u) =
      (((M.toFibre h).rowMap f n).app ⟨s (first p)⟩).hom (M.liftEquiv h ha L s n u) := by
  obtain ⟨u,rfl⟩ := (ha.restrict s _ n).2 u
  rw [Lift.restrict_hom,liftEquiv_restrict,liftEquiv_restrict,read_natural]

theorem liftEquiv_cup (c : Pair L L' L'') (s : Simplex X p) {i j : ℕ}
    (a : Lift.H π s (L.obj ⟨s (first p)⟩) i)
    (b : Lift.H π s (L'.obj ⟨s (first p)⟩) j) :
    M.liftEquiv h ha L'' s (i+j) (Lift.cup π s (c.bil ⟨s (first p)⟩) a b) =
      (Fibre.pair (M.graded h) c (Int.natCast_add i j).symm).bil ⟨s (first p)⟩
        (M.liftEquiv h ha L s i a) (M.liftEquiv h ha L' s j b) := by
  obtain ⟨a,rfl⟩ := (ha.restrict s _ i).2 a
  obtain ⟨b,rfl⟩ := (ha.restrict s _ j).2 b
  rw [Lift.restrict_cup,liftEquiv_restrict,liftEquiv_restrict,liftEquiv_restrict,read_cup]

theorem liftEquiv_sub (L : System k X) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (n : ℕ)
    (u : Lift.H π s (L.obj ⟨s (first p)⟩) n) :
    M.liftEquiv h ha L (s.comp (onDelta f)) n
      (Lift.hom π _ n (L.map (edge s (first p) (onDelta f (first m)))).hom
        (Lift.subH π s f _ n u)) =
      (((M.toFibre h).row L n).map (edge s (first p) (onDelta f (first m)))).hom
        (M.liftEquiv h ha L s n u) := by
  obtain ⟨u,rfl⟩ := (ha.restrict s _ n).2 u
  rw [Lift.restrict_subH,Lift.restrict_hom,liftEquiv_restrict]
  refine (M.liftEquiv_restrict h ha L (s.comp (onDelta f)) n _).trans ?_
  exact M.read_change h L s (onDelta f) (first p) (first m) n (ha.simplex s _ _) u

end Monodromy.Singular.Fib.Bundle
