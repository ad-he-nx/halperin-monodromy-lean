module

public import ArbitraryMonodromy.Eigenbasis
public import ArbitraryMonodromy.FiniteRange

@[expose] public section

/-! Logarithmic differentiation at an arbitrary field-valued point.
Use coordinates and linear forms so no comparison of Lie algebras
after a field extension is needed. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {K : Type z} [Field K] [Algebra k K]
    {ι : Type b} [Fintype ι] (P : GradedAction k G A) (B : Basis ι k A)
    (φ : (G → k) →ₐ[k] K) (D : Derivation k K K)

def coeff (i : ι) (x : A) : G → k := fun g => B.coord i (P.rep g x)

def backward (l : Dual k A) (i : ι) : G → k := fun g => l (P.rep g⁻¹ (B i))

def velocity (l : Dual k A) (x : A) : K :=
  ∑ i, φ (backward P B l i) * D (φ (coeff P B i x))

omit [Fintype ι] in
lemma coeff_add (i : ι) (x y : A) :
    coeff P B i (x+y) = coeff P B i x + coeff P B i y := by
  ext g
  simp [coeff]

omit [Fintype ι] in
lemma coeff_smul (i : ι) (a : k) (x : A) :
    coeff P B i (a • x) = a • coeff P B i x := by
  ext g
  simp [coeff]

lemma velocity_add (l : Dual k A) (x y : A) :
    velocity P B φ D l (x+y) = velocity P B φ D l x + velocity P B φ D l y := by
  simp only [velocity,coeff_add,map_add,mul_add,Finset.sum_add_distrib]

lemma velocity_smul (l : Dual k A) (a : k) (x : A) :
    velocity P B φ D l (a • x) = a • velocity P B φ D l x := by
  simp only [velocity,coeff_smul,map_smul,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]

lemma backward_apply (l : Dual k A) (f : G → A) :
    ∑ i, φ (backward P B l i) * φ (fun g => B.coord i (f g)) =
      φ (fun g => l (P.rep g⁻¹ (f g))) := by
  simp only [← map_mul, ← map_sum]
  apply congrArg φ
  funext g
  conv => rhs; rw [← B.sum_repr (f g),map_sum,map_sum]
  simp only [backward,Finset.sum_apply,Pi.mul_apply,Basis.coord_apply,map_smul,smul_eq_mul,mul_comm]

/-- Pull a moving functional through an ordinary change of coordinates. -/
lemma backward_expand (l : Dual k A) (j : ι) :
    ∑ i, l (B i) • φ (backward P B (B.coord i) j) = φ (backward P B l j) := by
  simp only [← map_smul, ← map_sum]
  apply congrArg φ
  funext g
  unfold backward
  conv => rhs; rw [← B.sum_repr (P.rep g⁻¹ (B j)),map_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,Basis.coord_apply,map_smul,smul_eq_mul,mul_comm]

lemma velocity_expand (l : Dual k A) (x : A) :
    ∑ i, l (B i) • velocity P B φ D (B.coord i) x = velocity P B φ D l x := by
  simp only [velocity,Finset.smul_sum,← smul_mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,backward_expand]

def move (L : Dual k K) : End k A where
  toFun x := ∑ i, L (velocity P B φ D (B.coord i) x) • B i
  map_add' := by
    intro x y
    simp only [velocity_add,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [velocity_smul,map_smul,RingHom.id_apply,Finset.smul_sum,smul_assoc]

lemma move_apply (L : Dual k K) (l : Dual k A) (x : A) :
    l (move P B φ D L x) = L (velocity P B φ D l x) := by
  rw [← velocity_expand P B φ D l x]
  change l (∑ i, L (velocity P B φ D (B.coord i) x) • B i) = _
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

end Monodromy.Torus
