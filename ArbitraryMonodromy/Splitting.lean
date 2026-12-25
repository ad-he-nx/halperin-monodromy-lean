module

public import ArbitraryMonodromy.Defect

@[expose] public section

/-! Averaging in the category of representations. The group itself can be infinite.
It suffices that the stabilizer of a retraction have finite index invertible in k. -/

noncomputable section
namespace Monodromy
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G]
    {X Y : Rep.{w} k G} (f : X ⟶ Y)

lemma split_of_linear (π : Y →ₗ[k] X)
    (inv : ∀ x, π (f.hom x) = x)
    (eqv : ∀ g y, π (Y.ρ g y) = X.ρ g (π y)) : IsSplitMono f := by
  let r : Y ⟶ X := Rep.ofHom (π.intertwiningMap_of_isIntertwiningMap Y.ρ X.ρ eqv)
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  apply Rep.hom_ext
  apply DFunLike.ext
  exact inv

abbrev onMaps (Y X : Rep.{w} k G) := Y.ρ.linHom X.ρ

lemma split_of_average {ι : Type*} [Fintype ι] (hc : (Fintype.card ι : k) ≠ 0)
    (P : ι → Y →ₗ[k] X) (hi : ∀ i x, P i (f.hom x) = x)
    (perm : ∀ g : G, ∃ e : Equiv.Perm ι, ∀ i, onMaps Y X g (P i) = P (e i)) :
    IsSplitMono f := by
  let π := (Fintype.card ι : k)⁻¹ • ∑ i, P i
  have fixed (g : G) : onMaps Y X g π = π := by
    obtain ⟨e, he⟩ := perm g
    unfold π
    rw [map_smul, map_sum, Fintype.sum_equiv e _ P he]
  apply split_of_linear f π
  · intro x
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, hi, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro g y
    have H := DFunLike.congr_fun (fixed g) (Y.ρ g y)
    change X.ρ g (π (Y.ρ g⁻¹ (Y.ρ g y))) = _ at H
    rwa [Representation.inv_self_apply, eq_comm] at H

lemma conjugate_inverse (π : Y →ₗ[k] X) (hi : ∀ x, π (f.hom x) = x)
    (g : G) (x : X) : onMaps Y X g π (f.hom x) = x := by
  change X.ρ g (π (Y.ρ g⁻¹ (f.hom x))) = x
  rw [← Rep.hom_comm_apply, hi, Representation.self_inv_apply]

/-- Maschke's averaging, with just the numerical assumption used in §5. -/
theorem split_finite [Finite G] (hc : (Nat.card G : k) ≠ 0)
    (hf : Function.Injective f.hom) : IsSplitMono f := by
  let := Fintype.ofFinite G
  let π := f.hom.toLinearMap.leftInverse
  have hi : ∀ x, π (f.hom x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)
  apply split_of_average f (by rwa [Fintype.card_eq_nat_card])
    (fun g : G => onMaps Y X g π) (conjugate_inverse f π hi)
  intro g
  refine ⟨Equiv.mulLeft g, fun a => ?_⟩
  change _ = onMaps Y X (g * a) π
  rw [map_mul]
  rfl

/-- Average over left cosets. A normal subgroup is unnecessary. -/
theorem split_over_cosets (H : Subgroup G) [Finite (G ⧸ H)]
    (hc : (Nat.card (G ⧸ H) : k) ≠ 0) (π : Y →ₗ[k] X)
    (hi : ∀ x, π (f.hom x) = x)
    (eqv : ∀ g ∈ H, ∀ y, π (Y.ρ g y) = X.ρ g (π y)) : IsSplitMono f := by
  let := Fintype.ofFinite (G ⧸ H)
  have fixed (g : G) (hg : g ∈ H) : onMaps Y X g π = π := by
    ext y
    change X.ρ g (π (Y.ρ g⁻¹ y)) = π y
    rw [← eqv g hg, Representation.self_inv_apply]
  let P (a : G ⧸ H) := onMaps Y X a.out π
  have mk (g : G) : P (g : G ⧸ H) = onMaps Y X g π := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    unfold P
    rw [hh, map_mul, mul_apply_eq_comp, fixed _ h.property]
  apply split_of_average f (by rwa [Fintype.card_eq_nat_card]) P
    (fun a => conjugate_inverse f π hi a.out)
  intro g
  refine ⟨MulAction.toPerm g, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    change onMaps Y X g (P (a : G ⧸ H)) = P ((g * a : G) : G ⧸ H)
    rw [mk, mk, map_mul]
    rfl

end Monodromy
