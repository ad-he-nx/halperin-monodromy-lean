module

public import ArbitraryMonodromy.SingularSide

@[expose] public section

/-! Ordinary homotopy lifting yields relative lifting. Pull back a
homotopy along the deformation of the prism and lift it, stopping at
the point-dependent time. This ensures equality on the entire prescribed
subspace even when homotopy lifts are nonunique. -/

noncomputable section
namespace Monodromy.Singular.Fib.DiskLifting
open Slide
open scoped unitInterval
universe v w
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {π : C(Y,X)} (h : DiskLifting π) {n : ℕ}

include h in
theorem relative (g : C(Box n,X)) (f : C({a : Box n // boundary a},Y))
    (hf : ∀ a, π (f a) = g a.val) :
    ∃ F : C(Box n,Y), (∀ a, π (F a) = g a) ∧ ∀ a : {z : Box n // boundary z}, F a.val = f a := by
  let R : C(Box n,{a : Box n // boundary a}) := ⟨fun a => ⟨run n (0,a),start a⟩,by fun_prop⟩
  obtain ⟨G,h₀,hg⟩ := h.prism n (f.comp R) (g.comp (run n)) (fun a => hf (R a))
  refine ⟨⟨fun a => G (time a,a),G.continuous.comp ((time_continuous n).prodMk continuous_id)⟩,
    fun a => (hg _ _).trans (congrArg g (finish a)),?_⟩
  intro a
  change G (time a.val,a.val) = f a
  rw [time_zero _ a.property,h₀]
  exact congrArg f (Subtype.ext (fixed _ a.property))

end Monodromy.Singular.Fib.DiskLifting
