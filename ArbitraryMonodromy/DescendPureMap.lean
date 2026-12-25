module

public import ArbitraryMonodromy.DescendPureSupport
public import ArbitraryMonodromy.GradedIso

@[expose] public section

/-! A homogeneous polynomial map with the prescribed kernel and
Hilbert function already presents the target algebra. The target need
not be assumed commutative. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
variable {ι k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : ℤ → Submodule k A} {w : ι → ℤ}
local notation "S" => MvPolynomial ι k
variable {I : Ideal (MvPolynomial ι k)}


variable (f : MvPolynomial ι k →ₐ[k] A) (ker : RingHom.ker f.toRingHom = I)
    (gr : ∀ d z, IsWeightedHomogeneous w z d → f z ∈ V d)
    (hw : ∀ i, 0 < w i) (hd : ∀ d, finrank k (V d) = Hilbert.dim w I d)

def descend : S ⧸ I →ₐ[k] A :=
  Ideal.Quotient.liftₐ I f (fun _ hx => RingHom.mem_ker.mp (ker.symm ▸ hx))

lemma descend_mk (z : S) : descend f ker (Ideal.Quotient.mk I z) = f z := rfl

theorem descend_injective : Function.Injective (descend f ker) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker ▸ RingHom.mem_ker.mpr hx)

variable [Finite ι] [GradedAlgebra V] [FiniteDimensional k A]

omit [GradedAlgebra V] in
include gr hw hd in
lemma descend_degree (d : ℤ) :
    (piece w I d).map (descend f ker).toLinearMap = V d := by
  have := Hilbert.finite_piece hw I d
  have le : (piece w I d).map (descend f ker).toLinearMap ≤ V d := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_piece.mp hz
    exact gr d p hp
  apply Submodule.eq_of_le_of_finrank_le le
  have e := Submodule.equivMapOfInjective (descend f ker).toLinearMap
    (descend_injective f ker) (piece w I d)
  exact ((hd d).trans e.finrank_eq).le

include gr hw hd in
theorem descend_surjective : Function.Surjective (descend f ker) := by
  change Function.Surjective (descend f ker).toLinearMap
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (DirectSum.Decomposition.isInternal V).submodule_iSup_eq_top]
  apply iSup_le
  intro d
  rw [← descend_degree f ker gr hw hd d]
  exact LinearMap.map_le_range

def equiv (gr : ∀ d z, IsWeightedHomogeneous w z d → f z ∈ V d)
    (hw : ∀ i, 0 < w i) (hd : ∀ d, finrank k (V d) = Hilbert.dim w I d) :
    A ≃ₐ[k] (S ⧸ I) :=
  (AlgEquiv.ofBijective _ ⟨descend_injective f ker,descend_surjective f ker gr hw hd⟩).symm

lemma mem (d : ℤ) (x : A) : equiv f ker gr hw hd x ∈ piece w I d ↔ x ∈ V d := by
  rw [← descend_degree f ker gr hw hd d]
  constructor
  · intro hx
    exact ⟨_,hx,(equiv f ker gr hw hd).symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    exact ((equiv f ker gr hw hd).apply_symm_apply y).symm ▸ hy

section
variable {B : Type*} [CommRing B] [Algebra k B] [FiniteDimensional k B]
    {W : ℤ → Submodule k B} [GradedAlgebra W]

def gradedIso (f : S →ₐ[k] B) (ker : RingHom.ker f.toRingHom = I)
    (gr : ∀ d z, IsWeightedHomogeneous w z d → f z ∈ W d)
    (hw : ∀ i, 0 < w i) (hd : ∀ d, finrank k (W d) = Hilbert.dim w I d) :
    GradedIso W (piece w I) :=
  ⟨equiv f ker gr hw hd,mem f ker gr hw hd⟩

end
end Monodromy.Pure
