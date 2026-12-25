module

public import ArbitraryMonodromy.SingularGeneratorFinite
public import ArbitraryMonodromy.PolynomialForms
public import ArbitraryMonodromy.DescendDGASimple

@[expose] public section

/-! The canonical free minimal model of a simply connected space,
built from the rational polynomial cone comparison. In the first
possible positive degree its actual generator space is the dual of the
rational homotopy group. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular
variable (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] {i j : ℕ}

theorem rational_connected : (rationalForms X).SimplyConnected :=
  ⟨unit_visible (rational X),constants_only (rational X),no_first (rational X)⟩

abbrev minimalForms := Minimal.limit (rationalForms X)

theorem minimal_quasiIso : (Minimal.projection (rationalForms X)).QuasiIso :=
  Minimal.quasiIso _ (rational_connected X)

def minimalH (i : ℕ) : (minimalForms X).H i ≃ₗ[ℚ] Singular.H ℚ X i :=
  ((Minimal.projection (rationalForms X)).equiv (minimal_quasiIso X) i).trans (rational X i)

theorem minimalH_cup (x : (minimalForms X).H i) (y : (minimalForms X).H j) :
    minimalH X (i+j) ((minimalForms X).cup i j x y) =
      cupH (minimalH X i x) (minimalH X j y) :=
  (congrArg (rational X (i+j))
    ((Minimal.projection (rationalForms X)).mapH_cup x y)).trans (rational_cup X _ _)

def firstSpace (x : X) (n : ℕ) (hc : Hurewicz.Connected x (n+1)) :
    (Minimal.generators (rationalForms X) n).V ≃ₗ[ℚ]
      Module.Dual ℚ (Hurewicz.rationalGroup x n) :=
  (Minimal.indecomposables (rationalForms X) n).trans
    (first_generators x n (Minimal.limit_minimal _) (minimalH X) hc)

def finiteH {n : ℕ} (h : Minimal.Stops (rationalForms X) n) (i : ℕ) :
    (Minimal.model (rationalForms X) n).H i ≃ₗ[ℚ] Singular.H ℚ X i :=
  ((Minimal.compare (rationalForms X) n).equiv
    (Minimal.finite_quasiIso _ (rational_connected X) h) i).trans (rational X i)

theorem finiteH_cup {n : ℕ} (h : Minimal.Stops (rationalForms X) n)
    (x : (Minimal.model (rationalForms X) n).H i)
    (y : (Minimal.model (rationalForms X) n).H j) :
    finiteH X h (i+j) ((Minimal.model (rationalForms X) n).cup i j x y) =
      cupH (finiteH X h i x) (finiteH X h j y) :=
  (congrArg (rational X (i+j))
    ((Minimal.compare (rationalForms X) n).mapH_cup x y)).trans (rational_cup X _ _)

end Monodromy.PL
