module

public import ArbitraryMonodromy.DescendUCTColumn
public import ArbitraryMonodromy.FilteredTrivialNatural

@[expose] public section

/-! Naturality and product compatibility of the identification of
zero-cochains with the product of fibre cohomologies. -/

noncomputable section
namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe u v w z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


variable [∀ x, FiniteDimensional k (A x)]

theorem atPoint_natural (f : L ⟶ L') (n : ℕ) (x : X)
    (z : (D k (Vertical.fiber π x)).Group n (Vertical.coeff π L x)) :
    (((M.toFibre h).rowMap f n).app ⟨x⟩).hom (M.atPoint h L n x z) =
      M.atPoint h L' n x ((D k _).change n
        ((pullback (Vertical.inc π x)).map ((pullback π).map f)) z) := by
  apply (M.rowEquiv h L' n ⟨x⟩).injective
  rw [← rowEquiv_natural,rowEquiv_atPoint,rowEquiv_atPoint,Vertical.trivialH_natural]

theorem atPoint_cup (c : Pair L L' L'') (x : X) {i j : ℕ}
    (a : (D k (Vertical.fiber π x)).Group i (Vertical.coeff π L x))
    (b : (D k (Vertical.fiber π x)).Group j (Vertical.coeff π L' x)) :
    (Fibre.pair (M.graded h) c (Int.natCast_add i j).symm).bil ⟨x⟩
      (M.atPoint h L i x a) (M.atPoint h L' j x b) =
      M.atPoint h L'' (i+j) x ((D k _).natCup
        ((c.pullback π).pullback (Vertical.inc π x)) i j (i+j) rfl a b) := by
  apply (M.rowEquiv h L'' (i+j) ⟨x⟩).injective
  rw [← rowEquiv_cup,rowEquiv_atPoint,rowEquiv_atPoint,rowEquiv_atPoint,
    Vertical.trivialH_cup π c]

end Monodromy.Singular.Fib.Bundle
