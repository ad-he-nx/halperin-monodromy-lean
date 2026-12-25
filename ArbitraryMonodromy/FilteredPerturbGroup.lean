module

public import ArbitraryMonodromy.FilteredPerturbLift

@[expose] public section

/-! The quotient comparison for a triangular perturbation. Projection
to the polynomial part followed by reduction modulo the equations is
an isomorphism on cohomology. -/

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

def incomingSpace (n : ℤ) := (LinearMap.range (P.δ (sub_add_cancel n 1))).comap
  (LinearMap.ker (P.D n)).subtype

abbrev Group (n : ℤ) := (LinearMap.ker (P.D n)) ⧸ P.incomingSpace n

def β (n : ℤ) := finrank k (P.Group n)

lemma mem_incomingSpace {x : LinearMap.ker (P.D n)} : x ∈ P.incomingSpace n ↔
    ∃ y, P.δ (sub_add_cancel n 1) y = x.val := Iff.rfl

def toH (n : ℤ) : LinearMap.ker (P.D n) →ₗ[k] P.Group n := (P.incomingSpace n).mkQ

theorem onto (n : ℤ) : Function.Surjective (P.toH n) := (P.incomingSpace n).mkQ_surjective

theorem toH_zero (x : LinearMap.ker (P.D n)) : P.toH n x = 0 ↔
    ∃ y, P.δ (sub_add_cancel n 1) y = x.val :=
  (Submodule.Quotient.mk_eq_zero _).trans P.mem_incomingSpace

def projection (n : ℤ) : P.Group n →ₗ[k] piece w (relations F) n :=
  (P.incomingSpace n).liftQ
    (((quotientMap w F n).codRestrict _ quotient_mem).comp (LinearMap.ker (P.D n)).subtype)
    (by
      intro x hx
      obtain ⟨y,hy⟩ := P.mem_incomingSpace.mp hx
      apply Subtype.ext
      exact (congrArg (quotientMap w F n) hy.symm).trans (P.quotient_boundary _ _))

lemma projection_apply (x : LinearMap.ker (P.D n)) :
    (P.projection n (P.toH n x)).val = Ideal.Quotient.mk _ (readPoly F (x.val 0).val) := rfl

variable [Fintype ι] (hw : ∀ j, 0 < w j) (hf : Homogeneous w F)
    (acyclic : ∀ i n, 0 < i → betti w F i n = 0)

include hw hf acyclic

theorem projection_bijective (n : ℤ) : Function.Bijective (P.projection n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := P.onto n a
    obtain ⟨y,_,he⟩ := P.primitive hw hf acyclic (sub_add_cancel n 1) x.val
      x.property (congrArg Subtype.val ha)
    exact (P.toH_zero x).mpr ⟨y,he⟩
  · intro t
    obtain ⟨x,hx,he⟩ := P.closed_lift hw hf acyclic t
    exact ⟨P.toH n ⟨x,hx⟩,Subtype.ext he⟩

def equiv (n : ℤ) : P.Group n ≃ₗ[k] piece w (relations F) n :=
  LinearEquiv.ofBijective _ (P.projection_bijective hw hf acyclic n)

theorem β_eq (n : ℤ) : P.β n = Hilbert.dim w (relations F) n :=
  (P.equiv hw hf acyclic n).finrank_eq

end Perturbation
end Monodromy.Pure
