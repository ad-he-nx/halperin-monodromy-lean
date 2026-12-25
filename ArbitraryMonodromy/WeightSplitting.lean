module

public import ArbitraryMonodromy.Splitting

@[expose] public section

/-! The representation-theoretic splitting in Corollary 3 once the weight
decompositions are given. We require no algebraic group API for this step. -/

noncomputable section
namespace Monodromy
open CategoryTheory Module
universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G]
    {X Y : Rep.{w} k G} {H : Subgroup G} {I J : Type*}

/-- A common eigenbasis for the action of H. -/
structure WeightBasis (H : Subgroup G) (X : Rep.{w} k G) (I : Type*) where
  basis : Basis I k X
  wt : I → H → k
  eigen : ∀ (g : H) (i : I), X.ρ g (basis i) = wt i g • basis i

namespace WeightBasis

variable (b : WeightBasis H Y J)

open scoped Classical in
def proj (χ : H → k) : Y →ₗ[k] Y :=
  b.basis.constr k fun j => if b.wt j = χ then b.basis j else 0

lemma coord_action (j : J) (g : H) (y : Y) :
    b.basis.coord j (Y.ρ g y) = b.wt j g * b.basis.coord j y := by
  classical
  have he : b.basis.coord j ∘ₗ Y.ρ g = b.wt j g • b.basis.coord j := by
    apply b.basis.ext
    intro i
    rw [LinearMap.comp_apply, b.eigen, map_smul, LinearMap.smul_apply]
    by_cases h : i = j
    · subst i; rfl
    · simp [Basis.coord_apply, h]
  exact DFunLike.congr_fun he y

open scoped Classical in
lemma coord_proj (χ : H → k) (j : J) (y : Y) :
    b.basis.coord j (b.proj χ y) = if b.wt j = χ then b.basis.coord j y else 0 := by
  have he : b.basis.coord j ∘ₗ b.proj χ =
      if b.wt j = χ then b.basis.coord j else 0 := by
    apply b.basis.ext
    intro i
    rw [LinearMap.comp_apply, proj, Basis.constr_basis]
    by_cases h : i = j
    · subst i; split <;> simp
    · split <;> split <;> simp [Basis.coord_apply, h]
  rw [← LinearMap.comp_apply, he]
  split <;> rfl

lemma proj_action (χ : H → k) (g : H) (y : Y) :
    b.proj χ (Y.ρ g y) = χ g • b.proj χ y := by
  have he : b.proj χ ∘ₗ Y.ρ g = χ g • b.proj χ := by
    apply b.basis.ext
    intro j
    rw [LinearMap.comp_apply, b.eigen, map_smul, LinearMap.smul_apply, proj, Basis.constr_basis]
    split
    · rename_i h; rw [h]
    · simp
  exact DFunLike.congr_fun he y

open scoped Classical in
lemma proj_eigen (χ ψ : H → k) (y : Y) (hy : ∀ g : H, Y.ρ g y = ψ g • y) :
    b.proj χ y = if ψ = χ then y else 0 := by
  apply b.basis.repr.injective
  ext j
  change b.basis.coord j _ = b.basis.coord j _
  rw [b.coord_proj]
  by_cases hn : b.basis.coord j y = 0
  · split <;> split <;> simp [hn]
  have hw : b.wt j = ψ := by
    funext g
    apply mul_right_cancel₀ hn
    rw [← b.coord_action, hy g, map_smul, smul_eq_mul]
  rw [hw]
  split <;> simp

end WeightBasis

/-- Keep only the weight-preserving part of an ordinary linear retraction, then
average over the components. No assumption that the group is finite. -/
theorem split_weights [Fintype I] [Finite (G ⧸ H)]
    (hc : (Nat.card (G ⧸ H) : k) ≠ 0) (a : WeightBasis H X I) (b : WeightBasis H Y J)
    (f : X ⟶ Y) (hf : Function.Injective f.hom) : IsSplitMono f := by
  classical
  let L := f.hom.toLinearMap.leftInverse
  have hL : ∀ x, L (f.hom x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)
  let π : Y →ₗ[k] X := ∑ i, ((a.basis.coord i).comp (L.comp (b.proj (a.wt i)))).smulRight (a.basis i)
  have he (y : Y) : π y =
      ∑ i, a.basis.coord i (L (b.proj (a.wt i) y)) • a.basis i := by
    simp only [π, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
  apply split_over_cosets f H hc π
  · suffices π.comp f.hom.toLinearMap = LinearMap.id from fun x => DFunLike.congr_fun this x
    apply a.basis.ext
    intro j
    change π (f.hom (a.basis j)) = a.basis j
    rw [he, Finset.sum_eq_single j]
    · have h : ∀ g : H, Y.ρ g (f.hom (a.basis j)) = a.wt j g • f.hom (a.basis j) := by
        intro g
        rw [← Rep.hom_comm_apply, a.eigen, map_smul]
      rw [b.proj_eigen _ _ _ h, ite_eq_left rfl, hL]
      simp [Basis.coord_apply]
    · intro i _ hij
      have h : ∀ g : H, Y.ρ g (f.hom (a.basis j)) = a.wt j g • f.hom (a.basis j) := by
        intro g
        rw [← Rep.hom_comm_apply, a.eigen, map_smul]
      rw [b.proj_eigen _ _ _ h]
      split
      · rw [hL]; simp [Basis.coord_apply, Ne.symm hij]
      · simp
    · simp
  · intro g hg y
    let u : H := ⟨g, hg⟩
    change π (Y.ρ u y) = X.ρ u (π y)
    rw [he, he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.proj_action, map_smul, map_smul, map_smul, a.eigen, smul_eq_mul, mul_smul,
      smul_comm]

end Monodromy
