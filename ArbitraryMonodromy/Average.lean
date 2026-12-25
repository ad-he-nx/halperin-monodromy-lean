module

public import ArbitraryMonodromy.RegularFunctions

@[expose] public section

/-! Averaging an ordinary linear retraction by the invariant integral. -/

namespace Monodromy.Reynolds
open CategoryTheory Module
universe u v w z
variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Type w} [CommRing A] [Algebra k A]
    {P : GradedAction k G A} (I : Reynolds P)
    {X Y : Rep.{z} k G} [FiniteDimensional k X] [FiniteDimensional k Y]

lemma separate {x y : X} (h : ∀ l : Dual k X, l x = l y) : x = y := by
  apply (Module.finBasis k X).equivFun.injective
  funext i
  exact h ((Module.finBasis k X).coord i)

include I in
theorem split (hx : RationalFor P X) (hy : RationalFor P Y)
    (f : X ⟶ Y) (inj : Function.Injective f.hom) : IsSplitMono f := by
  let r := f.hom.toLinearMap.leftInverse
  have inv : ∀ x, r (f.hom x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)
  let a := fun y : Y => I.vector (fun g => onMaps Y X g r y)
  let F := fun (y : Y) (l : Dual k X) (g : G) => l (onMaps Y X g r y)
  have reg (y l) : F y l ∈ P.functions := hx.conjugate hy _ _ _
  have eval (y l) : l (a y) = I.avg (F y l) := I.vector_apply _ (reg y) _
  let π : Y →ₗ[k] X := {
    toFun := a
    map_add' := by
      intro y z
      apply separate (X := X)
      intro l
      rw [eval, map_add, eval, eval, ← I.add _ (reg y l) _ (reg z l)]
      apply congrArg I.avg
      funext g
      simp only [F, Pi.add_apply, map_add]
    map_smul' := by
      intro c y
      apply separate (X := X)
      intro l
      rw [eval, map_smul, eval]
      change _ = c * _
      rw [← I.smul c _ (reg y l)]
      apply congrArg I.avg
      funext g
      simp only [F, Pi.smul_apply, map_smul]
  }
  apply split_of_linear f π
  · intro x
    apply separate (X := X)
    intro l
    change l (a _) = _
    rw [eval, show F (f.hom x) l = fun _ => l x from funext (fun g =>
      congrArg l (conjugate_inverse f r inv g x)), I.const]
  · intro g y
    apply separate (X := X)
    intro l
    change l (a _) = (l.comp (X.ρ g)) (a y)
    rw [eval, eval, ← I.left _ (reg (Y.ρ g y) l) g]
    apply congrArg I.avg
    funext h
    change l (X.ρ (g*h) (r (Y.ρ (g*h)⁻¹ (Y.ρ g y)))) = l (X.ρ g (X.ρ h (r (Y.ρ h⁻¹ y))))
    rw [mul_inv_rev, map_mul, map_mul]
    change l (X.ρ g (X.ρ h (r (Y.ρ h⁻¹ (Y.ρ g⁻¹ (Y.ρ g y)))))) = _
    rw [Representation.inv_self_apply]

end Monodromy.Reynolds
