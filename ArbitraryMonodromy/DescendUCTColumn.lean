module

public import ArbitraryMonodromy.DescendUCTRow
public import ArbitraryMonodromy.DescendNormal
public import ArbitraryMonodromy.FilteredTrivial
public import ArbitraryMonodromy.FilteredFibreClasses
public import ArbitraryMonodromy.SingularZero

@[expose] public section

/-! E₁ in base degree zero is the space of all zero-cochains with
coefficients in the tensor row. -/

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

def atPoint (L : System k X) (n : ℕ) (x : X) :
    (D k (Vertical.fiber π x)).Group n (Vertical.coeff π L x) ≃ₗ[k]
      ((M.toFibre h).row L n).obj ⟨x⟩ :=
  (Vertical.trivialH π L n x).trans (M.rowEquiv h L n ⟨x⟩).symm

lemma rowEquiv_atPoint (L : System k X) (n : ℕ) (x : X)
    (a : (D k (Vertical.fiber π x)).Group n (Vertical.coeff π L x)) :
    M.rowEquiv h L n ⟨x⟩ (M.atPoint h L n x a) = Vertical.trivialH π L n x a := by
  rw [atPoint,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

def zeroCochains (L : System k X) : (∀ x : X, L.obj ⟨x⟩) ≃ₗ[k] (C 0).obj L where
  toFun z σ := z (σ (first 0))
  invFun z := point z
  left_inv _ := rfl
  right_inv z := funext (point_simplex z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def firstColumn (L : System k X) (n : ℕ) :
    (complex k π L).E 1 (0,n) ≃ₗ[k] (C 0).obj ((M.toFibre h).row L n) :=
  (Vertical.firstColumn π L n).trans ((LinearEquiv.piCongrRight
    (M.atPoint h L n)).trans (zeroCochains _))

lemma firstColumn_apply (L : System k X) (n : ℕ) (z : (complex k π L).E 1 (0,n))
    (σ : Simplex X 0) :
    M.firstColumn h L n z σ =
      M.atPoint h L n (σ (first 0)) (Vertical.firstColumn π L n z (σ (first 0))) := rfl

lemma firstColumn_point (L : System k X) (n : ℕ) (z : (complex k π L).E 1 (0,n)) (x : X) :
    M.rowEquiv h L n ⟨x⟩ (point (M.firstColumn h L n z) x) =
      Vertical.trivialH π L n x (Vertical.firstColumn π L n z x) :=
  M.rowEquiv_atPoint h L n x _

lemma firstColumn_image (L : System k X) (n : ℕ) (z : (C 0).obj ((M.toFibre h).row L n)) :
    (∃ a, M.firstColumn h L n a = z) ↔ (data k X).Normal (n := 0)
      (L := (M.toFibre h).row L n) z :=
  iff_of_true ((M.firstColumn h L n).surjective z) ((data k X).normal_zero _)

end Monodromy.Singular.Fib.Bundle
