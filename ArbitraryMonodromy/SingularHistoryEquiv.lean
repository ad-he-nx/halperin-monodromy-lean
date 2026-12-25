module

public import ArbitraryMonodromy.SingularHistorySeed

@[expose] public section

/-! Any self-homotopy equivalence of a space acts by the monodromy of
an actual fibration over the circle, with fibre homotopy equivalent to
the original space. No inverse homeomorphism of that space is required. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open Fib
universe u v
variable {Z : Type u} [TopologicalSpace Z] (f : ContinuousMap.HomotopyEquiv Z Z)
   {k : Type v} [Field k] {n : ℕ}

def realizeEquiv : ContinuousMap.HomotopyEquiv (fibre (proj (shift f.toFun)) 0) Z :=
  (identify (shift f.toFun)).symm.toHomotopyEquiv.trans (evaluation f)

lemma realize_section :
    (realizeEquiv f).toFun.comp (sectionZero (shift f.toFun)) = eval f.toFun :=
  ContinuousMap.ext fun b =>
    congrArg (eval f.toFun) ((identify (shift f.toFun)).symm_apply_apply b)

lemma section_pull (x : H k Z n) :
    mapH k (sectionZero (shift f.toFun)) n (mapH k (realizeEquiv f).toFun n x) =
      mapH k (eval f.toFun) n x := by
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,realize_section]

theorem realizeHistory (x : H k Z n) :
    ((serre (shift f.toFun)).condition k).move (loop (-1)) n
       (mapH k (realizeEquiv f).toFun n x) =
      mapH k (realizeEquiv f).toFun n (mapH k f.toFun n x) := by
  have hi : Function.Injective (mapH k (sectionZero (shift f.toFun)) n) :=
    (homotopyEquiv (ModuleCat.of k k) (identify (shift f.toFun)).toHomotopyEquiv n).injective
  apply hi
  rw [realize,section_pull,section_pull]
  have he := induce_homotopic (ModuleCat.of k k) (f := f.toFun.comp (eval f.toFun))
    (g := (eval f.toFun).comp (shift f.toFun).toContinuousMap) ⟨intertwine f.toFun⟩ n
  rw [induce_comp,induce_comp] at he
  exact LinearMap.congr_fun he.symm x

end Monodromy.Singular.MappingTorus
