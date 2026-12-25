module

public import ArbitraryMonodromy.Hilbert

@[expose] public section

/-!
Cutting by a homogeneous equation of degree e. The error in the usual
recurrence is precisely the dimension of the kernel of multiplication.
Vanishing of the errors in all degrees is equivalent to regularity.
-/

noncomputable section
namespace Monodromy.Hilbert
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {h : MvPolynomial ι k} {e : ℤ}

def drop (w : ι → ℤ) (I : Ideal S) (h : S) (d : ℤ) :
    piece w I d →ₗ[k] piece w (cut I h) d := by
  refine LinearMap.codRestrict _ ((Ideal.Quotient.factorₐ k (le_cut I h)).toLinearMap.domRestrict
    (piece w I d)) ?_
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := mem_piece.mp hx
  exact mem_piece.mpr ⟨z, hz, rfl⟩

lemma onto (w : ι → ℤ) (I : Ideal S) (h : S) (d : ℤ) : Function.Surjective (drop w I h d) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := mem_piece.mp hx
  exact ⟨⟨_, mem_piece.mpr ⟨z, hz, rfl⟩⟩, rfl⟩

def times (I : Ideal S) (hh : IsWeightedHomogeneous w h e) (d : ℤ) :
    piece w I (d - e) →ₗ[k] piece w I d := by
  refine LinearMap.codRestrict _ ((LinearMap.mulLeft k (Ideal.Quotient.mk I h)).domRestrict
    (piece w I (d-e))) ?_
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := mem_piece.mp hx
  exact mem_piece.mpr ⟨h*z, by simpa using hh.mul hz, map_mul _ _ _⟩

lemma exact_at (gr : GradedIdeal w I) (hh : IsWeightedHomogeneous w h e) (d : ℤ) :
    LinearMap.ker (drop w I h d) = LinearMap.range (times I hh d) := by
  ext ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := mem_piece.mp hx
  rw [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
  change Ideal.Quotient.mk (cut I h) z = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, cut_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨_, mem_piece.mpr ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous
      (w := w) (d-e) a, rfl⟩⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk I h * Ideal.Quotient.mk I (component w (d-e) a) = Ideal.Quotient.mk I z
    rw [← map_mul, eq_comm, Ideal.Quotient.eq]
    have H := gr ha d
    rwa [map_sub, component_mul hh, component, hz.weightedHomogeneousComponent_same] at H
  · rintro ⟨⟨y, hy⟩, hy'⟩
    obtain ⟨a, _, rfl⟩ := mem_piece.mp hy
    refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
    rw [map_mul]
    exact (congrArg Subtype.val hy').symm

lemma regular_times (reg : RegularMod I h) (hh : IsWeightedHomogeneous w h e) (d : ℤ) :
    LinearMap.ker (times I hh d) = ⊥ := by
  apply bot_unique
  rintro ⟨x, hx⟩ hk
  obtain ⟨z, hz, rfl⟩ := mem_piece.mp hx
  have H := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
  change Ideal.Quotient.mk I h * Ideal.Quotient.mk I z = 0 at H
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at H
  rw [Submodule.mem_bot]
  exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (reg _ H))

lemma regular_of_times (gr : GradedIdeal w I) (hh : IsWeightedHomogeneous w h e)
    (inj : ∀ d, LinearMap.ker (times I hh d) = ⊥) : RegularMod I h := by
  intro z hz
  rw [← sum_weightedHomogeneousComponent w z,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp z)]
  apply Ideal.sum_mem
  intro i _
  have H := gr hz (i + e)
  rw [component_mul hh, add_sub_cancel_right] at H
  let y : piece w I (i + e - e) :=
    ⟨Ideal.Quotient.mk I (component w i z), mem_piece.mpr
      ⟨_, by rw [add_sub_cancel_right]; exact weightedHomogeneousComponent_isWeightedHomogeneous _ _, rfl⟩⟩
  have hy : y ∈ LinearMap.ker (times I hh (i+e)) := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change Ideal.Quotient.mk I h * Ideal.Quotient.mk I (component w i z) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact H
  rw [inj, Submodule.mem_bot] at hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hy)

variable [Finite ι]

theorem recurrence (hw : ∀ i, 0 < w i) (gr : GradedIdeal w I)
    (hh : IsWeightedHomogeneous w h e) (d : ℤ) :
    dim w (cut I h) d + dim w I (d - e) =
      dim w I d + finrank k (LinearMap.ker (times I hh d)) := by
  have := finite_piece hw I d
  have := finite_piece hw I (d-e)
  have f := (drop w I h d).finrank_range_add_finrank_ker
  have g := (times I hh d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto _ _ _ _), finrank_top, exact_at gr hh] at f
  unfold dim
  omega

theorem regular_iff (hw : ∀ i, 0 < w i) (gr : GradedIdeal w I)
    (hh : IsWeightedHomogeneous w h e) :
    RegularMod I h ↔ ∀ d, dim w (cut I h) d + dim w I (d - e) = dim w I d := by
  constructor
  · intro reg d
    rw [recurrence hw gr hh, regular_times reg, finrank_bot, add_zero]
  · intro recu
    apply regular_of_times gr hh
    intro d
    have := finite_piece hw I (d-e)
    apply Submodule.finrank_eq_zero.mp
    have f := recurrence hw gr hh d
    rw [recu] at f
    omega

end Monodromy.Hilbert
