module

public import ArbitraryMonodromy.SectionSixModel
public import ArbitraryMonodromy.KoszulAction

@[expose] public section

/-! The Pell transformation acts on the two generator differentials. -/

noncomputable section
namespace Monodromy.PL.SectionSix
open Singular Singular.Fib Pell Closed
variable {Y : Type} [TopologicalSpace Y] (M : Model ℚ Y Cup) (h : M.grade = Cup.monodromy.grade)

open DGA.Hirsch
abbrev first := image start 4 xy
abbrev second := image oneOdd 4 quad
abbrev u : model.obj 3 := (ι (n := 3) second).map 3 (ε (n := 3) first)
abbrev v : model.obj 3 := ε (n := 3) second

lemma du : model.d 3 u = twoOdd.map 4 xy := by
  unfold u
  rw [← (ι (n := 3) second).map_d,dε]
  rfl

lemma dv : model.d 3 v = twoOdd.map 4 quad := dε (n := 3) second

def transform (g : Z) (n : ℕ) : Poly w n →ₗ[ℚ] Poly w n :=
  ((Cup.substitute g).toLinearMap.comp (MvPolynomial.weightedHomogeneousSubmodule ℚ w n).subtype).codRestrict _
    (fun p => integral.mpr (Elimination.homogeneous_map (Cup.substitute g)
      (fun i => by rw [Cup.substitute,MvPolynomial.aeval_X]; exact Cup.form_weight _) (Closed.homogeneous p)))

def substitute (g : Z) : (free even).Hom (free even) where
  map := transform g
  map_d i _ := map_zero (transform g (i+1))
  map_unit := Subtype.ext (map_one (Cup.substitute g))
  map_mul _ _ _ _ x y := Subtype.ext (map_mul (Cup.substitute g) x.val y.val)

lemma transform_inv (g : Z) {n : ℕ} (p : Poly w n) :
    transform g n (transform g⁻¹ n p) = p := Subtype.ext (Koszul.substitute_inverse g p.val)

lemma first_transform : transform gen 4 xy = (17:ℚ) • xy + (6:ℚ) • quad := by
  apply Subtype.ext
  change Koszul.sigma rel₁ = (17:ℚ) • rel₁ + (6:ℚ) • rel₂
  rw [Koszul.first_quadric,Algebra.smul_def,Algebra.smul_def,map_ofNat,map_ofNat]

lemma second_transform : transform gen 4 quad = (48:ℚ) • xy + (17:ℚ) • quad := by
  apply Subtype.ext
  change Koszul.sigma rel₂ = (48:ℚ) • rel₁ + (17:ℚ) • rel₂
  rw [Koszul.second_quadric,Algebra.smul_def,Algebra.smul_def,map_ofNat,map_ofNat]

lemma first_inverse : transform gen⁻¹ 4 xy = (17:ℚ) • xy + (-6:ℚ) • quad := by
  apply Function.LeftInverse.injective (g := transform gen⁻¹ 4)
    (f := transform gen 4) (fun p => by simpa using transform_inv gen⁻¹ p)
  rw [transform_inv,map_add,map_smul,map_smul,first_transform,second_transform]
  module

lemma second_inverse : transform gen⁻¹ 4 quad = (-48:ℚ) • xy + (17:ℚ) • quad := by
  have hi : Function.Injective (transform gen 4) :=
    Function.LeftInverse.injective (g := transform gen⁻¹ 4) (fun p => by simpa using transform_inv gen⁻¹ p)
  apply hi
  rw [transform_inv,map_add,map_smul,map_smul,first_transform,second_transform]
  module

end Monodromy.PL.SectionSix

