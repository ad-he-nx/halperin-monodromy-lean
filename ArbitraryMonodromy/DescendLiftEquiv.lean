module

public import ArbitraryMonodromy.DescendLiftRestrict

@[expose] public section

/-! Identification of absolute cohomology on simplicial lifts with the
tensor row at the first vertex. The two comparison hypotheses are
separated from the algebra of the comparison. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m p : ℕ}
    (π : C(Y,X)) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (V : ModuleCat.{u} k) (n : ℕ)


open Fib Fib.Bundle

structure Agreement (k : Type u) [Field k] (π : C(Y,X)) : Prop where
  simplex : ∀ {p : ℕ} (s : Simplex X p) (t : Delta p) (n : ℕ),
    Function.Bijective (mapH k (Fib.incl π s t rfl) n)
  restrict : ∀ {p : ℕ} (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ),
    Function.Bijective (Lift.restrict π s V n)

variable {π} (ha : Agreement k π)

def Agreement.equiv (ha : Agreement k π) (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ) :
    Ordinary V (Over π s) n ≃ₗ[k] H π s V n :=
  LinearEquiv.ofBijective _ (ha.restrict s V n)

theorem subH_bijective (ha : Agreement k π)
    [fd : FiniteDimensional k (Singular.H k (fibre π (s (onDelta f (first m)))) n)] :
    Function.Bijective (subH π s f V n) := by
  let t := first m
  let g := onDelta f
  let r := restrictAlong π s g
  let i := Fib.incl π (s.comp g) t rfl
  let j := Fib.incl π s (g t) rfl
  have : FiniteDimensional k (Singular.H k (fibre π ((s.comp g) t)) n) := fd
  have bi : Function.Bijective (induce V i n) :=
    UCT.induce_bijective i n V (ha.simplex (s.comp g) t n)
  have bj : Function.Bijective (induce V j n) :=
    UCT.induce_bijective j n V (ha.simplex s (g t) n)
  have be : (induce V i n).comp (induce V r n) = induce V j n :=
    (induce_comp V r i n).symm
  have br : Function.Bijective (induce V r n) := by
    refine ⟨fun x y e => bj.injective ?_,fun y => ?_⟩
    · rw [← be,LinearMap.comp_apply,LinearMap.comp_apply,e]
    · obtain ⟨x,hx⟩ := bj.surjective (induce V i n y)
      exact ⟨x,bi.injective ((LinearMap.congr_fun be x).trans hx)⟩
  have e : subH π s f V n = ((restrict π (s.comp g) V n).comp (induce V r n)).comp
      (ha.equiv s V n).symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (ha.equiv s V n).surjective x
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact restrict_subH π s f V n x
  rw [e]
  exact ((ha.restrict _ V n).comp br).comp (ha.equiv s V n).symm.bijective

end Monodromy.Singular.Lift

namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


variable [∀ x, FiniteDimensional k (A x)] (ha : Lift.Agreement k π) {p m : ℕ}

def liftEquiv (L : System k X) (s : Simplex X p) (n : ℕ) :
    Lift.H π s (L.obj ⟨s (first p)⟩) n ≃ₗ[k] ((M.toFibre h).row L n).obj ⟨s (first p)⟩ :=
  (ha.equiv s _ n).symm.trans (LinearEquiv.ofBijective _
    (M.read_bijective h L s (first p) n (ha.simplex s (first p) n)))

lemma liftEquiv_restrict (L : System k X) (s : Simplex X p) (n : ℕ)
    (u : Ordinary (L.obj ⟨s (first p)⟩) (Over π s) n) :
    M.liftEquiv h ha L s n (Lift.restrict π s _ n u) = M.read h L s (first p) n u := by
  change M.liftEquiv h ha L s n (ha.equiv s _ n u) = _
  rw [liftEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

include M ha in
theorem subH_bijective (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (V : ModuleCat.{u} k) (n : ℕ) : Function.Bijective (Lift.subH π s f V n) := by
  have := (M ⟨s (onDelta f (first m))⟩).finite_degree n
  exact Lift.subH_bijective s f V n ha

end Monodromy.Singular.Fib.Bundle
