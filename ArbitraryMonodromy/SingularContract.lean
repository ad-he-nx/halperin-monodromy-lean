module

public import ArbitraryMonodromy.SingularOver

@[expose] public section

/-! Explicit contractions of the test spaces, stationary at the chosen point. -/

noncomputable section
namespace Monodromy.Singular.Fib
open scoped unitInterval
open Convexity

structure Contraction {T : Type} [TopologicalSpace T] (t : T) where
  run : C(I × T,T)
  start : ∀ x, run (0,x) = x
  stop : ∀ x, run (1,x) = t
  fixed : ∀ s, run (s,t) = t

namespace Contraction

def interval (t : I) : Contraction t where
  run := {
    toFun p := ⟨(1-(p.1:ℝ)) * p.2 + (p.1:ℝ) * t,by
      have h := sub_nonneg.mpr (unitInterval.le_one p.1)
      constructor
      · exact add_nonneg (mul_nonneg h (unitInterval.nonneg _))
          (mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))
      · linarith [mul_le_of_le_one_right h (unitInterval.le_one p.2),
          mul_le_of_le_one_right (unitInterval.nonneg p.1) (unitInterval.le_one t)]⟩
  }
  start x := Subtype.ext (by simp)
  stop x := Subtype.ext (by simp)
  fixed s := Subtype.ext (by simp; ring)

def prod {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {t : T} {u : U}
    (c : Contraction t) (d : Contraction u) : Contraction (t,u) where
  run := {toFun p := (c.run (p.1,p.2.1), d.run (p.1,p.2.2))}
  start x := Prod.ext (c.start x.1) (d.start x.2)
  stop x := Prod.ext (c.stop x.1) (d.stop x.2)
  fixed s := Prod.ext (c.fixed s) (d.fixed s)

def square (t : I × I) : Contraction t := (interval t.1).prod (interval t.2)

def simplex {n : ℕ} (t : Delta n) : Contraction t where
  run := {
    toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 t
    continuous_toFun := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
      unfold Function.comp
      refine continuous_pi fun i => ?_
      simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
        add_apply,smul_apply,smul_eq_mul]
      fun_prop
  }
  start _ := by simp
  stop _ := by simp
  fixed _ := by simp [convexCombPair_same]

end Contraction
end Monodromy.Singular.Fib
