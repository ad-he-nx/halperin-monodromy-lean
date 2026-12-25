module

public import ArbitraryMonodromy.DescendLoops

@[expose] public section

/-! Degree-one pullback along sums and negatives of based maps to a topological group. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {T : Type z} [TopologicalSpace T] {n : ℕ}

namespace Scalar
variable {G : Type w} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    [PathConnectedSpace X] {x : X}

theorem sum_pull (f g : C(X,G)) (hf : f x = 0) (hg : g x = 0)
    (a : H k G 1) : mapH k (f+g) 1 a = mapH k f 1 a + mapH k g 1 a := by
  let e : C(Multiplicative G,G) := ⟨Multiplicative.toAdd,continuous_id⟩
  let u : C(X,Multiplicative G) := ⟨fun x => Multiplicative.ofAdd (f x),f.continuous⟩
  let v : C(X,Multiplicative G) := ⟨fun x => Multiplicative.ofAdd (g x),g.continuous⟩
  have he := product_pull (x := x) u v (congrArg Multiplicative.ofAdd hf)
    (congrArg Multiplicative.ofAdd hg) (mapH k e 1 a)
  unfold mapH at he
  simp only [← LinearMap.comp_apply,← induce_comp] at he
  exact he

theorem neg_pull (f : C(X,G)) (hf : f x = 0) (a : H k G 1) :
    mapH k (-f) 1 a = -(mapH k f 1 a) := by
  have hz : mapH k (0 : C(X,G)) 1 a = 0 := by
    have e := sum_pull (0 : C(X,G)) 0 (x := x) rfl rfl a
    rw [add_zero] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  have he := sum_pull f (-f) hf (by change -(f x) = 0; rw [hf,neg_zero]) a
  rw [add_neg_cancel,hz] at he
  exact eq_neg_of_add_eq_zero_right he.symm

end Scalar

end Monodromy.Singular
