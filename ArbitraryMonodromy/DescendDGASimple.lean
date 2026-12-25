module

public import ArbitraryMonodromy.DescendFirstGenerators
public import ArbitraryMonodromy.DescendSphereModel

@[expose] public section

/-! Any differential graded algebra computing the cohomology of a
simply connected space satisfies the degree-zero and degree-one input
needed to start the minimal model construction. -/

noncomputable section
namespace Monodromy.PL.DGA
open Singular
variable {k X : Type} [Field k] [TopologicalSpace X] [SimplyConnectedSpace X]
    {A : DGA k} (e : ∀ i : ℕ, A.H i ≃ₗ[k] Singular.H k X i)

include e

lemma unit_visible : A.unit ≠ 0 := by
  intro h
  have hz (x : A.obj 0) : x = 0 := by
    have H := A.one_mul 0 x
    rw [h,LinearMap.map_zero₂] at H
    exact H.symm
  obtain ⟨z,hz'⟩ := (e 0).surjective (Fib.oneH k X)
  obtain ⟨z,rfl⟩ := A.onto 0 z
  rw [show z = 0 from Subtype.ext (hz z.val),map_zero,map_zero] at hz'
  exact zero_ne_one (Fib.Contractible.one_injective (k := k) (Classical.arbitrary X)
    (by change (0:k) • Fib.oneH k X = (1:k) • Fib.oneH k X; rw [one_smul,zero_smul,hz']))

lemma constants_only (z : A.Z 0) : ∃ c : k, z.val = c • A.unit := by
  let u : A.Z 0 := ⟨A.unit,A.closed⟩
  let g := (e 0).toLinearMap.comp (A.toH 0)
  have hi : Function.Injective g := (e 0).injective.comp A.zero_injective
  obtain ⟨a,ha⟩ := Fib.degree_zero (g z)
  obtain ⟨b,hb⟩ := Fib.degree_zero (g u)
  have hn : b ≠ 0 := by
    intro he
    rw [he,zero_smul] at hb
    exact unit_visible e (congrArg Subtype.val (hi (hb.symm.trans (map_zero _).symm)))
  refine ⟨a / b,?_⟩
  have H : z = (a/b) • u := hi (by rw [map_smul,←ha,←hb,smul_smul,div_mul_cancel₀ _ hn])
  exact congrArg Subtype.val H

lemma no_first : Subsingleton (A.H 1) := by
  have := Hurewicz.first_vanish (k := k) (Classical.arbitrary X) inferInstance
  exact (e 1).injective.subsingleton

end Monodromy.PL.DGA
