module

public import ArbitraryMonodromy.StandardForms

@[expose] public section

/-! Reading compatible forms induces a multiplicative equivalence on cohomology. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

variable (k) (X : Type) [TopologicalSpace X]

lemma map_boundaries (n : ℕ) :
    Submodule.map (cycles X n).toLinearMap ((diagram k).boundaries X n) =
      (Singular.D k X).boundaries n (Scalar.L k X) := by
  cases n with
  | zero =>
    rw [Diagram.boundaries,Submodule.map_bot,CochainData.boundaries]
  | succ n =>
    rw [Diagram.boundaries,CochainData.boundaries]
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨read X n ((diagram k).raw X a), Subtype.ext (read_d ((diagram k).raw X a)).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨z,rfl⟩ := (read (k := k) X n).surjective a
      exact ⟨_,⟨z,rfl⟩,Subtype.ext (read_d z)⟩

def equivalence (n : ℕ) : (diagram k).H X n ≃ₗ[k] H k X n :=
  Submodule.Quotient.equiv _ _ (cycles X n) (map_boundaries k X n)

lemma equivalence_toH (z : (diagram k).Z X n) :
    equivalence k X n ((diagram k).toH X n z) = Scalar.cls (cycles X n z) := rfl

lemma equivalence_cup (x : (diagram k).H X i) (y : (diagram k).H X j) :
    equivalence k X (i+j) ((product k).cup X i j x y) =
      cupH (equivalence k X i x) (equivalence k X j y) := by
  obtain ⟨a,rfl⟩ := (diagram k).onto X i x
  obtain ⟨b,rfl⟩ := (diagram k).onto X j y
  apply congrArg (Scalar.cls (k := k) (X := X) (n := i+j))
  exact Subtype.ext (read_cup ((diagram k).raw X a.val) ((diagram k).raw X b.val))

end Monodromy.PL.Standard

