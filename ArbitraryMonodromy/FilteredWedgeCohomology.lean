module

public import ArbitraryMonodromy.FilteredWedgeCover

@[expose] public section

/-! The two inclusions into a wedge of spheres jointly detect each
cohomology class. In particular there is no positive cohomology below
the common dimension. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open Module Fib
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Shell E)

namespace Wedge
variable (d : ℕ) [Fact (finrank ℝ E = d+1)] {k : Type} [Field k]
include d

lemma restrict_injective (i : ℕ) : Function.Injective (MV.restrictH k (U b) (V b) i) := by
  cases i with
  | zero => exact MV.restrict_zero_injective _ (cover b)
  | succ i =>
    have := contractible b d
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := (MV.exact_connecting (acyclic b k) i x).mp hx
    apply (MV.exact_difference _ _ a).mpr
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := Contractible.scalar a
      exact ⟨(c • oneH k (U b),0),by
        rw [MV.difference_apply]
        dsimp
        rw [map_smul,MV.map_one,map_zero,sub_zero]⟩
    | succ i => exact ⟨0,(map_zero _).trans (Contractible.positive a).symm⟩

lemma joint (i : ℕ) (x y : H k (W b) i)
    (h : mapH k (in₀ b) i x = mapH k (in₀ b) i y)
    (g : mapH k (in₁ b) i x = mapH k (in₁ b) i y) : x = y := by
  apply restrict_injective b d i
  apply Prod.ext
  · have he : mapH k (MV.inc (U b)) i = (mapH k (first b) i).comp (mapH k (in₀ b) i) :=
      (induce_homotopic (ModuleCat.of k k) ⟨deformationU b d⟩ i).trans (induce_comp _ _ _ _)
    change mapH k (MV.inc (U b)) i x = mapH k (MV.inc (U b)) i y
    rw [he,LinearMap.comp_apply,LinearMap.comp_apply,h]
  · have he : mapH k (MV.inc (V b)) i = (mapH k (second b) i).comp (mapH k (in₁ b) i) :=
      (induce_homotopic (ModuleCat.of k k) ⟨deformationV b d⟩ i).trans (induce_comp _ _ _ _)
    change mapH k (MV.inc (V b)) i x = mapH k (MV.inc (V b)) i y
    rw [he,LinearMap.comp_apply,LinearMap.comp_apply,g]

end Wedge

variable (n : ℕ) (dim : finrank ℝ E = n+3)
include dim

lemma wedge_joint (x y : H ℚ (W b) (n+2))
    (h : mapH ℚ (in₀ b) (n+2) x = mapH ℚ (in₀ b) (n+2) y)
    (k : mapH ℚ (in₁ b) (n+2) x = mapH ℚ (in₁ b) (n+2) y) : x = y := by
  have : Fact (finrank ℝ E = (n+2)+1) := ⟨dim⟩
  exact Wedge.joint b (n+2) (n+2) x y h k

variable [FiniteDimensional ℝ E]

lemma wedge_low (i : ℕ) (hi : 0 < i) (hi' : i < n+2) : Subsingleton (H ℚ (W b) i) := by
  have : Fact (finrank ℝ E = (n+2)+1) := ⟨dim⟩
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have hs : Subsingleton (H ℚ (Shell E) (j+1)) :=
    positive ℚ (n+1) dim j (by omega)
  exact ⟨fun x y => Wedge.joint b (n+2) (j+1) x y (hs.elim _ _) (hs.elim _ _)⟩

end Monodromy.Singular.Sphere
