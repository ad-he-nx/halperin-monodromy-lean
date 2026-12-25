module

public import ArbitraryMonodromy.GaloisSplitting

@[expose] public section

/-!
The Galois action on the graded automorphism group of a geometric
algebra with a homogeneous basis and multiplication table over k.
-/

noncomputable section
namespace Monodromy.Descent
open Module Transfer
universe u v w z
variable {k : Type v} [Field k] {K : Type u} [Field K] [Algebra k K]
    {A : Type w} [CommRing A] [Algebra K A] {V : ℤ → Submodule K A}
    {β : Type z} [Fintype β] {δ : β → ℤ}
    (B : Basis β K A) (σ : K ≃ₐ[k] K)

def TableOver (k : Type*) [Field k] [Algebra k K] (B : Basis β K A) : Prop :=
  ∀ i j m, B.equivFun (B i * B j) m ∈ Set.range (algebraMap k K)

def twist : A →+ A where
  toFun x := B.equivFun.symm fun i => σ (B.equivFun x i)
  map_zero' := by simp
  map_add' x y := by
    apply B.equivFun.injective
    simp only [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
    rfl

lemma twist_coord (x : A) (i : β) :
    B.equivFun (twist B σ x) i = σ (B.equivFun x i) := by
  change B.equivFun (B.equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma twist_scalar (c : K) (x : A) : twist B σ (c • x) = σ c • twist B σ x := by
  apply B.equivFun.injective
  ext i
  simp only [twist_coord,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

lemma twist_inv (x : A) : twist B σ (twist B σ.symm x) = x := by
  apply B.equivFun.injective
  ext i
  rw [twist_coord,twist_coord,AlgEquiv.apply_symm_apply]

lemma twist_basis (i : β) : twist B σ (B i) = B i := by
  classical
  apply B.equivFun.injective
  ext j
  rw [twist_coord,Basis.equivFun_self]
  split <;> simp

variable {B} (H : TableOver k B) (ad : Adapted B δ V)
include H in
lemma twist_mul (x y : A) : twist B σ (x*y) = twist B σ x * twist B σ y := by
  have eq (i j) : twist B σ (B i * B j) = B i * B j := by
    apply B.equivFun.injective
    ext m
    obtain ⟨c,hc⟩ := H i j m
    rw [twist_coord,← hc,σ.commutes]
  rw [← B.sum_repr x, ← B.sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,
    twist_scalar,twist_basis,eq]

include ad in
lemma twist_stable (d : ℤ) (x : A) (hx : x ∈ V d) : twist B σ x ∈ V d := by
  apply (ad.coords _ _).mpr
  intro i hi
  rw [twist_coord,(ad.coords _ _).mp hx i hi,map_zero]

variable (B)

def conjugated (g : group V) : A ≃ₗ[K] A where
  toFun x := twist B σ.symm (g.val (twist B σ x))
  invFun x := twist B σ.symm (g.val.symm (twist B σ x))
  map_add' x y := by simp
  map_smul' c x := by simp [twist_scalar]
  left_inv x := by simp [twist_inv, show ∀ y, twist B σ.symm (twist B σ y) = y from twist_inv B σ.symm]
  right_inv x := by simp [twist_inv, show ∀ y, twist B σ.symm (twist B σ y) = y from twist_inv B σ.symm]

variable {B}
include H ad in
lemma conjugated_preserves (g : group V) :
    Preserves V (conjugated B σ g).toLinearMap where
  mul x y := by
    change twist B σ.symm ((action V).rep g (twist B σ (x*y))) = _
    rw [twist_mul σ H,(action V).mul,twist_mul σ.symm H]
    rfl
  shift d x hx := by
    rw [sub_zero]
    exact twist_stable σ.symm ad d _ ((action V).stable g d _ (twist_stable σ ad d x hx))

def conjugatePoint (g : group V) (H : TableOver k B) (ad : Adapted B δ V) : group V :=
  ⟨conjugated B σ g,conjugated_preserves σ H ad g,conjugated_preserves σ H ad g⁻¹⟩

lemma coord_conjugate (g : group V) (i j : β) :
    σ (B.equivFun ((action V).rep (conjugatePoint σ g H ad) (B j)) i) =
      B.equivFun ((action V).rep g (B j)) i := by
  change σ (B.equivFun (twist B σ.symm (g.val (twist B σ (B j)))) i) = _
  rw [twist_basis,twist_coord,AlgEquiv.apply_symm_apply]
  rfl

end Monodromy.Descent
