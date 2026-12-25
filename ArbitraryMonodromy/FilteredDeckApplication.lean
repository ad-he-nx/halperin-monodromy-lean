module

public import ArbitraryMonodromy.BarGoal
public import ArbitraryMonodromy.FilteredDeckLifts
public import ArbitraryMonodromy.FilteredDeckLoop
public import ArbitraryMonodromy.DescendDeckBased
public import ArbitraryMonodromy.DescendContractible
public import ArbitraryMonodromy.SingularBarPath
public import ArbitraryMonodromy.SingularBarFree
public import ArbitraryMonodromy.SingularGeneratorType

@[expose] public section

/-! Applying fibre comparison to based paths with labelled endpoints.
The fibre is the component of the constant loop, and the differential
on its free algebra model is zero. -/

noncomputable section
namespace Monodromy.PL.Deck
open Singular BasedPath LoopOps Bar DGA
variable {X : Type} [TopologicalSpace X] (b : X)

theorem path_connected : (Shape.singular (Total b)).forms.SimplyConnected := by
  have := BasedPath.contractible b
  exact rational_connected (Total b)

theorem path_acyclic (i : ℕ) : Subsingleton ((Shape.singular (Total b)).forms.H (i+1)) := by
  have := BasedPath.contractible b
  have : Subsingleton (Singular.H ℚ (Total b) (i+1)) :=
    ⟨fun x y => (Fib.Contractible.positive x).trans (Fib.Contractible.positive y).symm⟩
  exact (rational (Total b) _).injective.subsingleton

variable [PathConnectedSpace X] (hc : (forms b).SimplyConnected)
    (fin : ∀ i, FiniteDimensional ℚ ((forms b).H i)) (goal : Bar.FibreComparison)

include hc fin goal in
theorem loop_extension (E : Extension (Minimal.limit (forms b))) :
    ∃ f : E.F.Hom (rationalForms (K b)), f.QuasiIso := by
  obtain ⟨g,hg,hz,_⟩ := Shape.reduced_quasi (shape b) (vertex b) hc
  obtain ⟨r,hr⟩ := goal (projection b) (vertex b) (based b)
    (fun s f => sub_quasi b s f) (path_connected b) (path_acyclic b) E
    (Minimal.limit_reduced _) (E.finite (fun i =>
      Minimal.finite_indecomposables (forms b) hc fin (i+2))) g hg hz
  refine ⟨(loopForms b).comp r,fun i => ?_⟩
  rw [Hom.mapH_comp]
  exact (loopForms_quasi b i).comp (hr i)

include hc fin goal in
theorem loop_model :
    ∃ E : Extension (Minimal.limit (forms b)),
      ∃ f : E.F.Hom (rationalForms (K b)), f.QuasiIso :=
  ⟨Bar.extension (forms b) hc.unit_ne,loop_extension b hc fin goal _⟩

end Monodromy.PL.Deck
