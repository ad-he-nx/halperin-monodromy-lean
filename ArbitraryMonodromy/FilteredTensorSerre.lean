module

public import ArbitraryMonodromy.FilteredFiniteCoefficients
public import ArbitraryMonodromy.FilteredScalarProduct

@[expose] public section

/-! A multiplicative tensor comparison for the scalar Serre spectral
sequence over a simply connected base. Each row only requires the
finite-dimensionality of the corresponding fibre cohomology group. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Filtered Module TensorProduct
universe u
variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X) {p q r j : ℕ}

def factors (k : Type u) [Field k] (p q : ℕ) :
    H k (fibre π b) q ⊗[k] H k X p →ₗ[k] (T k π).E 2 (p,q) :=
  (h.scalarSecond b k p q).symm.toLinearMap.comp (UCT.extend X p _)

lemma scalarSecond_factors (z : H k (fibre π b) q ⊗[k] H k X p) :
    h.scalarSecond b k p q (h.factors b k p q z) = UCT.extend X p _ z :=
  (h.scalarSecond b k p q).apply_symm_apply _

theorem factors_cup (v : H k (fibre π b) q) (w : H k (fibre π b) j)
    (x : H k X p) (y : H k X r) :
    (mult π k).onE 2 (sumGrade p q r j)
      (h.factors b k p q (v ⊗ₜ[k] x)) (h.factors b k r j (w ⊗ₜ[k] y)) =
     (-1:k)^(q*r) • h.factors b k (p+r) (q+j) (cupH v w ⊗ₜ[k] cupH x y) := by
  apply (h.scalarSecond b k (p+r) (q+j)).injective
  rw [scalarSecond_cup,map_smul,scalarSecond_factors,scalarSecond_factors,scalarSecond_factors,
    UCT.extend_cup]

theorem factors_bijective (p q : ℕ)
    (fd : FiniteDimensional k (H k X p) ∨ FiniteDimensional k (H k (fibre π b) q)) :
    Function.Bijective (h.factors b k p q) := by
  have he : Function.Bijective (UCT.extend (k:=k) X p (H k (fibre π b) q)) := by
    rcases fd with hx|hf
    · exact (UCT.equiv (k:=k) X p (H k (fibre π b) q)).bijective
    · exact (UCT.finiteEquiv (k:=k) X p (H k (fibre π b) q)).bijective
  exact (h.scalarSecond b k p q).symm.bijective.comp he

def fibreTensor (k : Type u) [Field k] (p q : ℕ)
    [FiniteDimensional k (H k (fibre π b) q)] :
    H k (fibre π b) q ⊗[k] H k X p ≃ₗ[k] (T k π).E 2 (p,q) :=
  LinearEquiv.ofBijective _ (h.factors_bijective b p q (.inr inferInstance))

end Monodromy.Singular.Fib.SerreLifting
