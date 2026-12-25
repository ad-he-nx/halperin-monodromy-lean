module

public import ArbitraryMonodromy.LogDerivative
public import ArbitraryMonodromy.RegularFunctions

@[expose] public section

/-! Finiteness of the image of every ratio of two entries in a column.
Division here is total, with value zero at a zero denominator. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {K : Type z} [Field K] [Algebra k K]
    {ι : Type b} [Fintype ι] (P : GradedAction k G A) (B : Basis ι k A)
    (φ : (G → k) →ₐ[k] K) (D : Derivation k K K)

omit [Fintype ι] in
lemma regular_coeff (i : ι) (x : A) : coeff P B i x ∈ P.functions :=
  Algebra.subset_adjoin ⟨x,B.coord i,Or.inl rfl⟩

omit [Fintype ι] in
lemma regular_backward (l : Dual k A) (i : ι) : backward P B l i ∈ P.functions :=
  Algebra.subset_adjoin ⟨B i,l,Or.inr rfl⟩

omit [Group G] in
lemma eval_div (f g : G → k) : φ (f / g) = φ f / φ g := by
  by_cases hg : φ g = 0
  · have e : f / g = (f / g / g) * g := by
      funext a
      simp only [Pi.div_apply,Pi.mul_apply]
      by_cases h : g a = 0
      · simp [h]
      · rw [div_mul_cancel₀ _ h]
    rw [e,map_mul,hg,mul_zero,div_zero]
  · have e : f / g * g * g = f * g := by
      funext a
      simp only [Pi.div_apply,Pi.mul_apply]
      by_cases h : g a = 0
      · simp [h]
      · rw [div_mul_cancel₀ _ h]
    have he := congrArg φ e
    simp only [map_mul] at he
    exact (eq_div_iff hg).mpr (mul_right_cancel₀ hg he)

theorem ratios [CharZero k] {δ : ι → ℤ} (ad : Adapted B δ P.grade)
    (j : ι) (eig : B j ∈ common P.grade) (i a : ι) :
    (Set.range (coeff P B i (B j) / coeff P B a (B j))).Finite := by
  apply finite_range
  intro L _ _ ψ d
  rw [eval_div,Derivation.leibniz_div,column_derivative P B ψ d ad _ _ eig,
    column_derivative P B ψ d ad _ _ eig,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

end Monodromy.Torus
