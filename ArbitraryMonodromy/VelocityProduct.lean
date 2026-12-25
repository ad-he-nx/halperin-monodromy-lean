module

public import ArbitraryMonodromy.Velocity

@[expose] public section

/-! Differentiating the multiplication table and translating back by
the inverse action gives an ordinary infinitesimal automorphism. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {K : Type z} [Field K] [Algebra k K]
    {ι : Type b} [Fintype ι] (P : GradedAction k G A) (B : Basis ι k A)
    (φ : (G → k) →ₐ[k] K) (D : Derivation k K K)

def mix (i a : ι) (x : A) : G → k := fun g => B.coord i (B a * P.rep g x)

lemma mix_expand (i a : ι) (x : A) :
    mix P B i a x = ∑ j, B.coord i (B a * B j) • coeff P B j x := by
  funext g
  unfold mix
  conv => lhs; rw [← B.sum_repr (P.rep g x),Finset.mul_sum,map_sum]
  simp only [coeff,Finset.sum_apply,Pi.smul_apply,mul_smul_comm,map_smul,Basis.coord_apply,
    smul_eq_mul,mul_comm]

lemma coeff_mul (i : ι) (x y : A) :
    coeff P B i (x*y) = ∑ a, coeff P B a x * mix P B i a y := by
  funext g
  unfold coeff
  conv => lhs; rw [P.mul, ← B.sum_repr (P.rep g x),Finset.sum_mul,map_sum]
  simp only [mix,Finset.sum_apply,Pi.mul_apply,smul_mul_assoc,map_smul,Basis.coord_apply,smul_eq_mul]

lemma differentiate_product (i : ι) (x y : A) :
    D (φ (coeff P B i (x*y))) =
      (∑ a, φ (mix P B i a x) * D (φ (coeff P B a y))) +
      (∑ a, φ (mix P B i a y) * D (φ (coeff P B a x))) := by
  rw [coeff_mul]
  simp only [map_sum,map_mul,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  congr 1
  simp only [mix_expand,map_sum,map_smul,Derivation.map_smul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,smul_mul_assoc,mul_comm (B j)]

lemma translate_mix (l : Dual k A) (a : ι) (x : A) :
    ∑ i, φ (backward P B l i) * φ (mix P B i a x) =
      φ (backward P B (l.comp (LinearMap.mul k A x)) a) := by
  unfold mix
  rw [backward_apply P B φ l (fun g => B a * P.rep g x)]
  apply congrArg φ
  funext g
  rw [P.mul,Representation.inv_self_apply,mul_comm]
  rfl

lemma translate_sum (l : Dual k A) (x y : A) :
    ∑ i, φ (backward P B l i) * (∑ a, φ (mix P B i a x) * D (φ (coeff P B a y))) =
      velocity P B φ D (l.comp (LinearMap.mul k A x)) y := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,translate_mix,velocity]

lemma velocity_product (l : Dual k A) (x y : A) :
    velocity P B φ D l (x*y) =
      velocity P B φ D (l.comp (LinearMap.mul k A x)) y +
      velocity P B φ D (l.comp (LinearMap.mul k A y)) x := by
  rw [velocity]
  simp only [differentiate_product,mul_add,Finset.sum_add_distrib,translate_sum]

lemma move_mul (L : Dual k K) (x y : A) :
    move P B φ D L (x*y) = move P B φ D L x * y + x * move P B φ D L y := by
  apply B.equivFun.injective
  funext i
  change B.coord i _ = B.coord i _
  rw [move_apply,velocity_product,map_add,← move_apply,← move_apply, map_add]
  rw [add_comm, mul_comm (move P B φ D L x) y]
  rfl

end Monodromy.Torus
