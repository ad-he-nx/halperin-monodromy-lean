module

public import ArbitraryMonodromy.FilteredPerturbLower
public import ArbitraryMonodromy.FilteredEulerCancel
public import ArbitraryMonodromy.FilteredEulerSeries
public import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section

/-! The pure and perturbed complexes have the same Euler characteristic
when the pure cohomology has finite support. Positive Euler
characteristic then forces balance for even polynomial weights. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

namespace Perturbation
variable (P : Perturbation w F) {m : ℤ}
open Finset

lemma pureBetti_finite (finite : ∀ i, (Function.support (betti w F i)).Finite) :
    (Function.support (pureBetti w F)).Finite := by
  let f := fun (i : ℕ) (n : ℤ) => betti w F i (n+i)
  have he (i : ℕ) : Function.HasFiniteSupport (f i) := by
    change (Function.support (betti w F i ∘ Equiv.addRight (i : ℤ))).Finite
    rw [Function.support_comp_eq_preimage]
    exact (finite i).preimage (Equiv.addRight _).injective.injOn
  exact Function.HasFiniteSupport.sum he _

variable [Fintype ι] (hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    (finite : ∀ i, (Function.support (betti w F i)).Finite)
include hw hf finite

include P in
theorem euler :
    (Function.support P.β).Finite ∧
    (∑ᶠ n, (-1:ℤ)^n.natAbs * pureBetti w F n) = ∑ᶠ n, (-1:ℤ)^n.natAbs * P.β n :=
  signed_cancel (pureBetti_finite finite) (P.perturb_excess hw hf)

theorem χ_finite_positive (positive : 0 < ∑ᶠ n, (-1:ℤ)^n.natAbs * P.β n)
    (even : ∀ i n, Odd n → betti w F i n = 0) :
    (Function.support (χ w F)).Finite ∧ 0 < ∑ᶠ n, χ w F n :=
  Pure.χ_finite_positive (pureBetti_finite finite)
    (positive.trans_eq (P.euler hw hf finite).2.symm) (fun _ => rfl) even

theorem balanced (positive : 0 < ∑ᶠ n, (-1:ℤ)^n.natAbs * P.β n)
    (even : ∀ i n, Odd n → betti w F i n = 0)
    (he : ∀ f ∈ F, 0 < f.2) : F.length = Fintype.card ι := by
  obtain ⟨h,p⟩ := P.χ_finite_positive hw hf finite positive even
  exact χ_length hw hf he h p

end Perturbation
end Monodromy.Pure
