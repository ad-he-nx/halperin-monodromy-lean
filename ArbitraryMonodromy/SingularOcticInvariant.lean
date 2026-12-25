module

public import ArbitraryMonodromy.SingularOcticCover
public import ArbitraryMonodromy.DescendOrbit

@[expose] public section

/-! The quotient cohomology inside torus cohomology is exactly the
subspace invariant under pullback by the signed cyclic permutation. -/

noncomputable section
namespace Monodromy.Singular.Octic

theorem inj (n : ℕ) : Function.Injective (mapH ℚ q n) := (covers.invariants n).1

theorem mem {n : ℕ} (x : H ℚ T n) :
    x ∈ LinearMap.range (mapH ℚ q n) ↔ mapH ℚ rot.toContinuousMap n x = x :=
  ((covers.invariants n).2 x).trans (invariant x)

lemma restrict_unit {n : ℕ} (x : H ℚ X n) :
    mapH ℚ q n (mapH ℚ pell.toContinuousMap n x) =
      mapH ℚ unit.toContinuousMap n (mapH ℚ q n x) := by
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,← LinearMap.comp_apply,← induce_comp]
  rfl

end Monodromy.Singular.Octic
