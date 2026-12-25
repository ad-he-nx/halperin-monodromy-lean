module

public import ArbitraryMonodromy.RegularParam
public import ArbitraryMonodromy.RationalRepresentations

@[expose] public section

/-!
Corollary 3 on points of the graded automorphism group. Over an
algebraically closed field of characteristic zero we exhibit an algebraic
isomorphism from a split torus onto the Zariski identity component.
Both directions are tested on the full algebras of regular functions.
-/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {ι : Type b} [Fintype ι] {V : ℤ → Submodule k A} {δ : ι → ℤ}
    {B : Basis ι k A} (h : Diagonal (action V) B) (ad : Adapted B δ V)
    {J : Type z} (L : Basis J ℤ h.lattice)

namespace Diagonal
variable [Fintype J]

theorem inverse_regular [Infinite k] (f : (J → kˣ) → k) (hf : f ∈ laurent k J) :
    ∃ r ∈ (action V).functions, ∀ t, r (h.param ad L t) = f t := by
  let g : (J → kˣ) → origin (action V) := fun t =>
    ⟨_,(h.param_image ad L).le (Set.mem_range_self t)⟩
  have inv (t) (j : J) : (L j).val.toMul (g t) = t j := by
    have e : h.coordinates L (g t) = t :=
      h.param_injective ad L (h.param_coords ad L (g t))
    exact congrFun e j
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨j,rfl | rfl⟩ := hf
    · obtain ⟨r,hr,er⟩ := (h.regular (L j)).1
      refine ⟨r,hr,fun t => ?_⟩
      exact (er (g t)).trans (congrArg Units.val (inv t j))
    · obtain ⟨r,hr,er⟩ := (h.regular (L j)).2.1
      refine ⟨r,hr,fun t => ?_⟩
      exact (er (g t)).trans (congrArg (fun x : kˣ => (x⁻¹ : kˣ).val) (inv t j))
  | algebraMap a => exact ⟨_,(action V).functions.algebraMap_mem a,fun _ => rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨_,(action V).functions.add_mem ha hb,fun t => congrArg₂ (·+·) (ea t) (eb t)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨_,(action V).functions.mul_mem ha hb,fun t => congrArg₂ (·*·) (ea t) (eb t)⟩

end Diagonal

/-- An injective regular homomorphism from a split torus with image exactly
the identity component. Pullback is onto the Laurent polynomial functions,
so the inverse is regular on this closed subset too. -/
structure SplitComponent (V : ℤ → Submodule k A) where
  rank : ℕ
  param : (Fin rank → kˣ) →* group V
  injective : Function.Injective param
  image : Set.range param = origin (action V)
  regular : Regular (action V).functions param
  inverse : ∀ f ∈ laurent k (Fin rank),
    ∃ r ∈ (action V).functions, ∀ t, r (param t) = f t

end Monodromy.Torus

namespace Monodromy
open Torus Transfer Module
variable {k A : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] {V : ℤ → Submodule k A}

/-- Corollary 3, first assertion, in the classical point-set formulation. -/
theorem WeightedCI.identity_torus (H : WeightedCI V) : Nonempty (SplitComponent V) := by
  obtain ⟨ι,_,B,δ,ad,h⟩ := diagonalize (action V) H
  let L := Module.finBasis ℤ h.lattice
  exact ⟨⟨_,h.param ad L,h.param_injective ad L,h.param_image ad L,
    h.param_regular ad L,h.inverse_regular ad L⟩⟩

end Monodromy
