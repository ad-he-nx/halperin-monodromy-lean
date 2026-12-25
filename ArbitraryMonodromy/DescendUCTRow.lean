module

public import ArbitraryMonodromy.DescendUCTModel
public import ArbitraryMonodromy.SingularBundle

@[expose] public section

/-! Identification of a tensor row at any stalk with ordinary cohomology
of the fibre with values in that stalk. Path transport extends linearly
from scalar transport, with no restriction on the dimension of L. -/

noncomputable section
namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe u v w z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


include h in
theorem finite_stalks [PathConnectedSpace X] (b : X)
    (H₀ : WeightedCI ((M.toFibre h).grade ⟨b⟩)) :
    ∀ x, FiniteDimensional k (A x) := by
  let : FiniteDimensional k (A ⟨b⟩) := H₀.finite
  exact fun x => (M.linear h (LocalSystems.path b x).hom).finiteDimensional

variable [∀ x, FiniteDimensional k (A x)]

def rowEquiv (L : System k X) (n : ℕ) (x : FundamentalGroupoid X) :
    ((M.toFibre h).row L n).obj x ≃ₗ[k] Ordinary (L.obj x) (fibre π x.as) n :=
  (M x).coefficients n (L.obj x)

lemma rowEquiv_tmul (L : System k X) (n : ℕ) (x : FundamentalGroupoid X)
    (v : L.obj x) (z : H k (fibre π x.as) n) :
    M.rowEquiv h L n x (v ⊗ₜ[k] (M x).degree n z) =
      UCT.extend (fibre π x.as) n (L.obj x) (v ⊗ₜ[k] z) :=
  (M x).coefficients_tmul n v z

lemma rowEquiv_natural (f : L ⟶ L') (n : ℕ) (x : FundamentalGroupoid X)
    (z : ((M.toFibre h).row L n).obj x) :
    UCT.hom (fibre π x.as) n (f.app x).hom (M.rowEquiv h L n x z) =
      M.rowEquiv h L' n x ((((M.toFibre h).rowMap f n).app x).hom z) :=
  (M x).coefficients_natural n (f.app x).hom z

theorem rowEquiv_cup (c : Pair L L' L'') (x : FundamentalGroupoid X) {i j : ℕ}
    (a : ((M.toFibre h).row L i).obj x) (b : ((M.toFibre h).row L' j).obj x) :
    UCT.cup (c.bil x) (M.rowEquiv h L i x a) (M.rowEquiv h L' j x b) =
      M.rowEquiv h L'' (i+j) x
        ((Fibre.pair (M.graded h) c (Int.natCast_add i j).symm).bil x a b) :=
  (M x).coefficients_cup (i := i) (j := j) (c.bil x)
    (Fibre.product (M.graded h) x (Int.natCast_add i j).symm) (fun _ _ => rfl) a b

lemma rowEquiv_transport_tmul (L : System k X) (f : x ⟶ y) (n : ℕ)
    (v : L.obj x) (z : H k (fibre π x.as) n) :
    M.rowEquiv h L n y ((((M.toFibre h).row L n).map f).hom
      (v ⊗ₜ[k] (M x).degree n z)) =
      UCT.extend (fibre π y.as) n (L.obj y) ((L.map f).hom v ⊗ₜ[k] h.move f n z) := by
  change M.rowEquiv h L n y ((L.map f).hom v ⊗ₜ[k]
    (M.toFibre h).gradeMap f n ((M x).degree n z)) = _
  rw [M.gradeMap_degree,M.rowEquiv_tmul]

end Monodromy.Singular.Fib.Bundle
