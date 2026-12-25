module

public import ArbitraryMonodromy.SerreTheorems

@[expose] public section

/-! Passing collapse along a homotopy equivalence of the fibre. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {π : C(Y,X)}
    {A : Type u} [CommRing A] [Algebra k A]

namespace Fib.Model
variable {Z : Type w} [TopologicalSpace Z] (M : Model k Z A)
    (e : ContinuousMap.HomotopyEquiv Y Z)

/-- Carry a graded algebra calculation from a homotopy model to the fibre. -/
def along : Model k Y A :=
  M.pull (fun n => (homotopyEquiv (ModuleCat.of k k) e n).symm)
    (fun x y => mapH_cup e.invFun x y)

lemma along_grade : (M.along e).grade = M.grade :=
  M.pull_grade (fun n => (homotopyEquiv (ModuleCat.of k k) e n).symm)
    (fun x y => mapH_cup e.invFun x y)

lemma along_embed (n : ℕ) (x : H k Z n) :
    (M.along e).embed n (mapH k e.toFun n x) = M.embed n x := by
  let L := homotopyEquiv (ModuleCat.of k k) e n
  refine (M.pull_embed (fun n => (homotopyEquiv (ModuleCat.of k k) e n).symm)
    (fun x y => mapH_cup e.invFun x y) n (mapH k e.toFun n x)).trans ?_
  exact congrArg (M.embed n) (L.symm_apply_apply x)

end Fib.Model

namespace Fib.DiskLifting
variable (h : DiskLifting π) (b : X) {Z : Type w} [TopologicalSpace Z]
    (e : ContinuousMap.HomotopyEquiv (fibre π b) Z)
    (M : Model k Z A)

include h e in
theorem homotopy_collapse (field : FieldRange k A) (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) : Pages.Collapse (sequence k π).obj := by
  have hc : WeightedCI (M.along e).grade := by rwa [M.along_grade]
  have he : ∀ i, Odd i → (M.along e).grade i = ⊥ := by rwa [M.along_grade]
  rcases field with h0 | ⟨p,hp,_,_,small⟩
  · exact h.theorem_one b (M.along e) hc he
  · have : Fact p.Prime := ⟨hp⟩
    exact h.theorem_five b (M.along e) p small hc he

end Fib.DiskLifting

end Monodromy.Singular
