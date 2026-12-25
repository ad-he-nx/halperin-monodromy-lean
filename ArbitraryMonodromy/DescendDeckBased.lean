module

public import ArbitraryMonodromy.DescendDeckEdges
public import ArbitraryMonodromy.FilteredDeckEndpoint
public import ArbitraryMonodromy.BarConnected

@[expose] public section

/-! Any pair of vertices of the labelled singular set can be joined
by an edge. Any triangle of compatible edges has a filler. This is the
simple connectivity property used by the based-path comparison. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems.SimplexData Fib.RelativeRead
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X)

omit [PathConnectedSpace X] in
lemma simplex_zero (s : Simplex X 0) : ContinuousMap.const _ (s (first 0)) = s :=
  ContinuousMap.ext fun t => congrArg s
    ((inferInstance : Subsingleton (Convexity.StdSimplex ℝ (Fin 1))).elim _ t)

theorem joins (v w : Simple b 0) :
    ∃ a : Simple b 1, face b a (omitAt 0 1) = v ∧ face b a (omitAt 0 0) = w := by
  obtain ⟨s,h₀,h₁,h⟩ := edges b (v.1 (first 0)) (w.1 (first 0)) (w.2*v.2⁻¹)
  refine ⟨(s,v.2),?_,?_⟩
  · rw [source_face]
    exact Prod.ext ((congrArg (ContinuousMap.const _) h₀).trans (simplex_zero _)) rfl
  · rw [target_face]
    exact Prod.ext ((congrArg (ContinuousMap.const _) h₁).trans (simplex_zero _))
      (by change period b s * v.2 = w.2;rw [h,inv_mul_cancel_right])

theorem triangle (u v w : Simple b 1)
    (h₀ : face b u (omitAt 0 1) = face b v (omitAt 0 1))
    (h₁ : face b u (omitAt 0 0) = face b w (omitAt 0 1))
    (h₂ : face b v (omitAt 0 0) = face b w (omitAt 0 0)) :
    ∃ t : Simple b 2, face b t (omitAt 1 2) = u ∧ face b t (omitAt 1 1) = v ∧
      face b t (omitAt 1 0) = w := by
  rw [source_face,source_face,Prod.mk.injEq] at h₀
  rw [target_face,source_face,Prod.mk.injEq] at h₁
  rw [target_face,target_face,Prod.mk.injEq] at h₂
  have he : period b w.1 * period b u.1 = period b v.1 := by
    apply mul_right_cancel (b := u.2)
    rw [mul_assoc,h₁.2,h₀.2,h₂.2]
  obtain ⟨s,su,sv,sw⟩ := fill_edges b u.1 v.1 w.1 (DFunLike.congr_fun h₀.1 (first 0))
    (DFunLike.congr_fun h₁.1 (first 0)) (DFunLike.congr_fun h₂.1.symm (first 0)) he
  refine ⟨(s,u.2),Prod.ext su ?_,Prod.ext sv ?_,Prod.ext sw ?_⟩
  · change turn b s (omitAt 1 2) * u.2 = u.2
    rw [turn_last,one_mul]
  · change turn b s (omitAt 1 1) * u.2 = v.2
    rw [turn_last,one_mul,h₀.2]
  · change turn b s (omitAt 1 0) * u.2 = w.2
    rw [turn_triangle,su,h₁.2]

end Monodromy.Singular.Deck

namespace Monodromy.PL.Deck
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X)

theorem based_at (v : (shape b).obj 0) : Shape.Based (shape b) v :=
  ⟨Singular.Deck.joins b v,fun u t w hu ht => Singular.Deck.triangle b u t w (hu.trans ht.symm)⟩

theorem based : Shape.Based (shape b) (vertex b) := based_at b _

end Monodromy.PL.Deck
