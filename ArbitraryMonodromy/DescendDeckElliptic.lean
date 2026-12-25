module

public import ArbitraryMonodromy.DescendDeckIterate

@[expose] public section

/-! The finite-generator criterion in both directions. A finite list
of generators already ensures finiteness of every homogeneous piece,
irrespective of the total cohomological dimension. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular.Hurewicz

namespace DGA.Minimal
variable {k : Type} [Field k] (B : DGA k) [Finite (Index B)]

theorem finite_generators (i : ℕ) : FiniteDimensional k (generators B i).V := by
  have : Finite (BasisIndex B i) :=
    Finite.of_injective (fun a => (⟨i,a⟩ : Index B)) (fun _ _ h => by simpa using h)
  exact Module.Finite.of_basis (basis B i)

theorem finite_pieces (n : ℕ) : FiniteDimensional k ((limit B).obj n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      apply FiniteDimensional.of_surjective (LinearMap.toSpanSingleton k _ (limit B).unit)
      intro x
      obtain ⟨c,hc⟩ := (limit_reduced B).degreeZero x
      exact ⟨c,hc.symm⟩
    | 1 =>
      have := (limit_minimal B).degree_one
      infer_instance
    | i+2 =>
      have := finite_products (n := i+1) (limit_minimal B) fun j hj => ih j (by omega)
      have := finite_generators B i
      apply FiniteDimensional.of_surjective
        (((limit B).decomposable (i+2)).subtype.coprod (generator B i))
      intro z
      obtain ⟨a,v,ha⟩ := split B z
      exact ⟨(⟨_,old_product B a⟩,v),ha⟩

theorem finite_support :
    (Function.support (fun i => Module.finrank k ((limit B).Q (i+2)))).Finite := by
  refine (Set.finite_range (fun a : Index B => a.1)).subset ?_
  intro i hi
  by_contra hn
  have : IsEmpty (BasisIndex B i) := ⟨fun a => hn ⟨⟨i,a⟩,rfl⟩⟩
  have := (basis B i).repr.injective.subsingleton
  have := (indecomposables B i).surjective.subsingleton
  exact hi (Module.finrank_zero_of_subsingleton)

end DGA.Minimal

variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]

theorem FiniteGenerators.cohomology (small : FiniteGenerators Y) (i : ℕ) :
    FiniteDimensional ℚ (Singular.H ℚ Y i) := by
  have := Minimal.finite_pieces (rationalForms Y) i
  exact (minimalH Y i).finiteDimensional

namespace Deck
variable (h : LoopModels) (y : Y)

include h in
theorem finite_iff (fin : ∀ i, FiniteDimensional ℚ (Singular.H ℚ Y i)) :
    FiniteGenerators Y ↔
      (Function.support (fun i => Module.finrank ℚ (rationalGroup y i))).Finite := by
  constructor
  · intro small
    rw [← funext (rank h y fin)]
    exact Minimal.finite_support _
  · intro bounded
    have := homotopy_finite h y fin
    exact Minimal.finite_index_of_iso y _ (compare h y fin) bounded

include h in
theorem elliptic_iff :
    RationallyElliptic y ↔ FiniteGenerators Y ∧ BettiFinite Y := by
  refine ⟨fun e => ⟨e.of_loopModels h,e.finite⟩,?_⟩
  rintro ⟨small,finite⟩
  exact ⟨homotopy_finite h y small.cohomology,(finite_iff h y small.cohomology).mp small,
    small.cohomology,finite⟩

end Deck
end Monodromy.PL
