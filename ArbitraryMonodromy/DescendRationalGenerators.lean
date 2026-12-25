module

public import ArbitraryMonodromy.DescendRationalFirst
public import ArbitraryMonodromy.SingularGeneratorForms

@[expose] public section

/-! The first rational homotopy group and the first nonzero space of
generators of the polynomial minimal model have the same degree and
are dual. This comparison does not require finite generation, even for
the torsion in the lower homotopy groups. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular Singular.Hurewicz
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)

namespace DGA
variable {A : DGA ℚ} (h : A.MinimalDifferential)
    (e : ∀ i : ℕ, A.H i ≃ₗ[ℚ] Singular.H ℚ X i)

include e in
lemma below_rational (hc : RationalBelow x n) (i : ℕ) (hi : 0 < i) (hin : i < n+2) :
    Subsingleton (A.H i) := by
  have := rational_vanish x hc i hi hin
  exact (e i).injective.subsingleton

include h e

def rational_generators (hc : RationalBelow x n) :
    A.Q (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (h.low (below_rational x n e hc) (by omega) (by omega)).trans
    ((e (n+2)).trans (rational_first x n hc))

theorem generators_below_iff :
    RationalBelow x n ↔ ∀ i : ℕ, i < n → Subsingleton (A.Q (i+2)) := by
  constructor
  · intro hn i hi
    exact A.trivial_Q _ (h.vanish (below_rational x n e hn) _ (by omega) (by omega))
  · intro q
    apply (rational_iff x n).mpr
    have hz (i : ℕ) (hi : 0 < i) (hin : i < n+2) : Subsingleton (A.Q i) := by
      by_cases he : i = 1
      · subst i
        exact A.trivial_Q 1 h.degree_one
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
      exact q j (by omega)
    intro i hi
    have := A.vanish_from_Q hz (i+2) (by omega) (by omega)
    have e' : A.obj (i+2) ≃ₗ[ℚ] A.H (i+2) :=
      h.lowH (A.vanish_from_Q hz) (by omega) (by omega)
    exact (e'.trans (e (i+2))).surjective.subsingleton

end DGA

def rationalFirstSpace (hc : RationalBelow x n) :
    (Minimal.generators (rationalForms X) n).V ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (Minimal.indecomposables (rationalForms X) n).trans
    (rational_generators x n (Minimal.limit_minimal _) (minimalH X) hc)

theorem rationalFirstSpace_rank (hc : RationalBelow x n) :
    Module.finrank ℚ (Minimal.generators (rationalForms X) n).V =
      Module.finrank ℚ (rationalGroup x n) :=
  (rationalFirstSpace x n hc).finrank_eq.trans Subspace.dual_finrank_eq

theorem rationalFirstSpace_finite (hc : RationalBelow x n) :
    FiniteDimensional ℚ (Minimal.generators (rationalForms X) n).V ↔
      FiniteDimensional ℚ (rationalGroup x n) := by
  let e := rationalFirstSpace x n hc
  constructor
  · intro h
    exact (Module.finite_dual_iff ℚ).mp (Module.Finite.of_surjective _ e.surjective)
  · intro h
    exact Module.Finite.of_surjective _ e.symm.surjective

theorem generators_iff :
    RationalBelow x n ↔ ∀ i : ℕ, i < n → Subsingleton (Minimal.generators (rationalForms X) i).V := by
  rw [generators_below_iff x n (Minimal.limit_minimal _) (minimalH X)]
  constructor
  · intro h i hi
    have := h i hi
    exact (Minimal.indecomposables _ i).injective.subsingleton
  · intro h i hi
    have := h i hi
    exact (Minimal.indecomposables _ i).surjective.subsingleton

theorem stops_zero_iff :
    Minimal.Stops (rationalForms X) 0 ↔ ∀ i : ℕ, Subsingleton (rationalGroup x i) := by
  rw [Minimal.stops_iff]
  constructor
  · intro h i
    exact ((generators_iff x (i+1)).mpr (fun j _ => h j (Nat.zero_le j))) i (Nat.lt_succ_self _)
  · intro h i _
    exact (generators_iff x (i+1)).mp (fun j _ => h j) i (Nat.lt_succ_self _)

end Monodromy.PL
