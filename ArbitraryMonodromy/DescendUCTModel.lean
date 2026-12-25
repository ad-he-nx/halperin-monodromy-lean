module

public import ArbitraryMonodromy.DescendUCTNatural
public import ArbitraryMonodromy.SingularModel

@[expose] public section

/-! A graded model of scalar cohomology supplies isomorphisms with
cohomology with coefficients in arbitrary vector spaces. -/

noncomputable section
namespace Monodromy.Singular.Fib.Model
open LocalSystems CategoryTheory TensorProduct
universe u v w
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y]
    {A : Type u} [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (M : Model k Y A) (n : ℕ) {V W U : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]

include M in
theorem finite_degree : FiniteDimensional k (H k Y n) :=
  FiniteDimensional.of_injective _ (M.embed_injective n)

def coefficients (V : Type u) [AddCommGroup V] [Module k V] :
    V ⊗[k] M.grade n ≃ₗ[k] Ordinary (ModuleCat.of k V) Y n :=
  have := M.finite_degree n
  (TensorProduct.congr (LinearEquiv.refl k V) (M.degree n).symm).trans (UCT.equiv Y n V)

lemma coefficients_tmul (v : V) (x : H k Y n) :
    M.coefficients n V (v ⊗ₜ[k] M.degree n x) = UCT.extend Y n V (v ⊗ₜ[k] x) := by
  rw [coefficients,LinearEquiv.trans_apply,congr_tmul,LinearEquiv.symm_apply_apply]
  rfl

lemma coefficients_natural (f : V →ₗ[k] W) (x : V ⊗[k] M.grade n) :
    UCT.hom Y n f (M.coefficients n V x) =
      M.coefficients n W (TensorProduct.map f LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v x =>
    obtain ⟨x,rfl⟩ := (M.degree n).surjective x
    rw [map_tmul,LinearMap.id_apply,coefficients_tmul,coefficients_tmul,UCT.natural_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma coefficients_cup {i j : ℕ} (B : V →ₗ[k] W →ₗ[k] U)
    (P : M.grade i →ₗ[k] M.grade j →ₗ[k] M.grade (↑(i+j : ℕ)))
    (hP : ∀ x y, (P x y).val = x.val * y.val)
    (x : V ⊗[k] M.grade i) (y : W ⊗[k] M.grade j) :
    UCT.cup B (M.coefficients i V x) (M.coefficients j W y) =
      M.coefficients (i+j) U (TensorProduct.map₂ B P x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | tmul v x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul w y =>
      obtain ⟨x,rfl⟩ := (M.degree i).surjective x
      obtain ⟨y,rfl⟩ := (M.degree j).surjective y
      have e : P (M.degree i x) (M.degree j y) = M.degree (i+j) (cupH x y) :=
        Subtype.ext ((hP _ _).trans (M.embed_cup x y).symm)
      change _ = M.coefficients (i+j) U (B v w ⊗ₜ[k] P (M.degree i x) (M.degree j y))
      rw [e,coefficients_tmul,coefficients_tmul,coefficients_tmul,UCT.extend_cup]

end Monodromy.Singular.Fib.Model
