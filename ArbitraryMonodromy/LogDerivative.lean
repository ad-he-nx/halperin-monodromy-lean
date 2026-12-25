module

public import ArbitraryMonodromy.VelocityProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! The logarithmic derivative is diagonal in the basis constructed
above. Each projective coordinate ratio therefore has zero derivative. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {K : Type z} [Field K] [Algebra k K]
    {ι : Type b} [Fintype ι] (P : GradedAction k G A) (B : Basis ι k A)
    (φ : (G → k) →ₐ[k] K) (D : Derivation k K K)

variable {δ : ι → ℤ} (ad : Adapted B δ P.grade)

include ad in
lemma move_mem (L : Dual k K) : move P B φ D L ∈ tangent P.grade := by
  refine ⟨?_,move_mul P B φ D L⟩
  intro d x hx
  rw [ad.coords]
  intro i hi
  change B.coord i _ = 0
  rw [move_apply]
  suffices velocity P B φ D (B.coord i) x = 0 by rw [this,map_zero]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : δ a = d
  · have z : backward P B (B.coord i) a = 0 := by
      funext g
      exact (ad.coords d _).mp (P.stable g⁻¹ d _ (ha ▸ ad.self a)) i hi
    rw [z,map_zero,zero_mul]
  · have z : coeff P B a x = 0 := by
      funext g
      exact (ad.coords d _).mp (P.stable g d _ hx) a ha
    rw [z,map_zero,map_zero,mul_zero]

include ad in
lemma off_diagonal {i j : ι} (h : i ≠ j) (eig : B j ∈ common P.grade) :
    velocity P B φ D (B.coord i) (B j) = 0 := by
  classical
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro L
  obtain ⟨a,e⟩ := eig _ (move_mem P B φ D ad L)
  rw [← move_apply, e, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    ite_eq_right h,smul_zero]

lemma cancel_inverse (i a : ι) :
    ∑ t, φ (coeff P B i (B t)) * φ (backward P B (B.coord t) a) =
      algebraMap k K (B.coord i (B a)) := by
  rw [← φ.commutes]
  simp only [← map_mul,← map_sum]
  apply congrArg φ
  funext g
  have he : B.coord i (P.rep g (P.rep g⁻¹ (B a))) = B.coord i (B a) := by
    rw [Representation.self_inv_apply]
  conv at he => lhs; rw [← B.sum_repr (P.rep g⁻¹ (B a)),map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,Basis.coord_apply] at he
  simp only [coeff,backward,Pi.mul_apply,Finset.sum_apply,Basis.coord_apply,
    Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  simpa only [mul_comm] using he

lemma decompose (i : ι) (x : A) :
    ∑ t, φ (coeff P B i (B t)) * velocity P B φ D (B.coord t) x =
      D (φ (coeff P B i x)) := by
  classical
  simp only [velocity,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,cancel_inverse,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply,apply_ite (algebraMap k K),map_one,map_zero,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

include ad in
theorem column_derivative (i j : ι) (eig : B j ∈ common P.grade) :
    D (φ (coeff P B i (B j))) =
      φ (coeff P B i (B j)) * velocity P B φ D (B.coord j) (B j) := by
  rw [← decompose]
  apply Finset.sum_eq_single j
  · intro a _ ha
    rw [off_diagonal P B φ D ad ha eig,mul_zero]
  · simp

end Monodromy.Torus
