module

public import ArbitraryMonodromy.DescendPowerBasis

@[expose] public section

/-! A one-dimensional reduced cohomology group in degree d > 0
determines the entire algebra as the dual numbers, with generator in
degree d. For even d this is an even weighted complete intersection. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems CategoryTheory Truncated
universe u v
variable {k : Type u} [Field k] {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y]

theorem one_nonzero (k : Type u) [Field k] (Y : Type v) [TopologicalSpace Y] [Nonempty Y] :
    (1 : Total k Y) ≠ 0 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty Y)
  intro h
  have he : oneH k Y = 0 := DirectSum.of_injective _ (β := H k Y)
    (h.trans (map_zero (single (k := k) (Y := Y) 0)).symm)
  exact one_ne_zero (Contractible.one_injective (k := k) b
    (by change (1:k) • oneH k Y = (0:k) • oneH k Y; rw [one_smul,zero_smul,he]))

theorem degree_zero (x : H k Y 0) : ∃ c : k, c • oneH k Y = x := by
  obtain ⟨b⟩ := (inferInstance : Nonempty Y)
  let L := constant Y (ModuleCat.of k k)
  obtain ⟨z,rfl⟩ := (D k Y).onto 0 L x
  obtain ⟨u,hu⟩ := (cocycle_zero_iff (L := L) z.val).mp z.property
  refine ⟨u.val ⟨b⟩,?_⟩
  change _ • (D k Y).toH 0 L ((D k Y).sectionCycle (scalarUnit k Y)) = _
  rw [← map_smul]
  apply congrArg ((D k Y).toH 0 L)
  apply Subtype.ext
  rw [← hu]
  funext σ
  have h : (u.val ⟨b⟩ : k) = u.val ⟨σ (first 0)⟩ := u.property
    (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk (σ (first 0)) from
      ⟦PathConnectedSpace.somePath _ _⟧)
  exact (mul_one (show k from u.val ⟨b⟩)).trans h

namespace Sphere

abbrev Idx := ULift.{u} Unit
abbrev Ring (k : Type u) [Field k] := Truncated.Algebra Idx.{u} k 2

theorem dimension (k : Type u) [Field k] : Module.finrank k (Ring k) = 2 := dim _ k 2

variable {d : ℕ}

theorem powers (e : H k Y (d+1) ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ d+1 → Subsingleton (H k Y (i+1))) :
    PowersOf (e.symm 1) 2 := by
  refine ⟨by decide,Nat.succ_pos d,?_,?_,?_⟩
  · intro i hi
    have or : i = 0 ∨ i = 1 := by omega
    rcases or with rfl|rfl
    · rw [pow_zero]
      exact one_nonzero k Y
    · rw [pow_one]
      intro h
      have hz : e.symm 1 = 0 := DirectSum.of_injective (d+1) (β := H k Y)
        (h.trans (map_zero (single (k := k) (Y := Y) (d+1))).symm)
      exact one_ne_zero (e.symm.injective (hz.trans (map_zero _).symm))
  · intro i hi
    have or : i = 0 ∨ i = 1 := by omega
    rcases or with rfl|rfl
    · rw [zero_mul,pow_zero]
      intro z
      obtain ⟨c,rfl⟩ := degree_zero z
      exact ⟨c,map_smul _ _ _⟩
    · rw [one_mul,pow_one]
      intro z
      refine ⟨e z,?_⟩
      rw [← map_smul,← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]
  · intro n hn
    cases n with
    | zero => exact (hn 0 (by decide) (zero_mul _)).elim
    | succ n => exact vanish n (fun he => hn 1 (by decide) ((one_mul _).trans he.symm))

def sphereModel (e : H k Y (d+1) ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ d+1 → Subsingleton (H k Y (i+1))) :
    Model k Y (Ring k) := (powers e vanish).model Idx.{u}

lemma sphereModel_grade (e : H k Y (d+1) ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ d+1 → Subsingleton (H k Y (i+1))) :
    (sphereModel e vanish).grade = piece (weight Idx.{u} (d+1)) (ideal Idx.{u} k 2) :=
  (powers e vanish).model_grade _

def model (e : H k Y 2 ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ 2 → Subsingleton (H k Y (i+1))) :
    Model k Y (Ring k) := sphereModel (d := 1) e vanish

theorem complete_intersection (e : H k Y 2 ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ 2 → Subsingleton (H k Y (i+1))) :
    WeightedCI (model e vanish).grade := by
  rw [model,sphereModel_grade]
  exact Powers.weighted (positive _ (by decide)) (fun _ => by decide)

theorem even (e : H k Y 2 ≃ₗ[k] k)
    (vanish : ∀ i : ℕ, i+1 ≠ 2 → Subsingleton (H k Y (i+1))) :
    ∀ i, Odd i → (model e vanish).grade i = ⊥ := by
  rw [model,sphereModel_grade]
  exact fun _ hi => Powers.even_piece _ (fun _ => ⟨1,rfl⟩) hi

end Sphere
end Monodromy.Singular.Fib
