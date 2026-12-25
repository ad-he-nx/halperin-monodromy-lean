module

public import ArbitraryMonodromy.SingularLiftFibre
public import ArbitraryMonodromy.SingularSweep

@[expose] public section

/-! The inclusion of the simplicial lifts in the singular simplices of
the pullback over a simplex induces an isomorphism in cohomology. The
ambient homotopy is constructed by relative simplex lifting and chosen
so its prism over a lift remains a lift. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Convexity Semi
open scoped unitInterval
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : C(Y,X)}
    (h : SerreLifting π) {p n : ℕ} (s : Simplex X p)

def intoLifts : Semi.Map (singular (Over π s)) (Lift.semi π s) :=
  (Lift.fromVertex π s).comp (h.retract s (Sweep.contraction p))

def swept : Family (singular (Over π s)) (Over π s) :=
  (h.ambient s (Sweep.contraction p)).reverse

lemma swept_start (a : Simplex (Over π s) n) (y : Delta n) :
    (h.swept s).run a (0,y) =
      Lift.incl (show Lift π s n from (h.intoLifts s).app a) y := by
  change (h.ambient s (Sweep.contraction p)).run a (unitInterval.symm 0,y) =
    (Lift.fromFibre π s _).incl y
  rw [unitInterval.symm_zero]
  exact (h.ambient_stop s (Sweep.contraction p) a y).trans
    (DFunLike.congr_fun (Lift.incl_fromFibre π s _) y).symm

lemma swept_stop (a : Simplex (Over π s) n) (y : Delta n) :
    (h.swept s).run a (1,y) = a y := by
  change (h.ambient s (Sweep.contraction p)).run a (unitInterval.symm 1,y) = _
  rw [unitInterval.symm_one]
  exact h.ambient_start s (Sweep.contraction p) a y

def sweptPrism : PrismData ((Lift.inclusion π s).comp (h.intoLifts s))
    (ident (singular (Over π s))) :=
  (h.swept s).prismOf _ _ (fun x y => h.swept_start s x y)
    (fun x y => h.swept_stop s x y)

lemma swept_cell (a : Lift π s n) (i : ℕ) (x : Delta (n+1)) :
    (((h.swept s).cell a.incl i) x).val.1 = onDelta (Sweep.vertices a.θ i) x := by
  change Sweep.sweep (unitInterval.symm (unitInterval.symm
    (StdSimplex.homeomorphI (onDelta (Prism.time n i) x))))
    (onDelta a.θ (onDelta (Prism.space n i) x)) = _
  rw [unitInterval.symm_symm,Sweep.prism]

def liftedCell (a : Lift π s n) (i : ℕ) : Lift π s (n+1) where
  θ := Sweep.vertices a.θ i
  «σ» := ⟨fun x => (((h.swept s).cell a.incl i) x).val.2,by fun_prop⟩
  eqn := ContinuousMap.ext fun x =>
    ((((h.swept s).cell a.incl i) x).property).trans (congrArg s (h.swept_cell s a i x))

lemma liftedCell_incl (a : Lift π s n) (i : ℕ) :
    (h.liftedCell s a i).incl = (h.swept s).cell a.incl i := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (Prod.ext (h.swept_cell s a i x).symm rfl)

def liftedPrism : PrismData ((h.intoLifts s).comp (Lift.inclusion π s))
    (ident (Lift.semi π s)) :=
  PrismData.ofInjective (Lift.inclusion π s) (Lift.incl_injective π s)
    (((h.swept s).pre (Lift.inclusion π s)).prismOf _ _
      (fun a y => h.swept_start s (Lift.incl a) y)
      (fun a y => h.swept_stop s (Lift.incl a) y))
    (fun a i => h.liftedCell s a i) (fun a i => h.liftedCell_incl s a i)

include h in
theorem lift (V : ModuleCat.{u} k) (s : Simplex X p) (n : ℕ) :
    Function.Bijective (Lift.restrict π s V n) := by
  let A := Lift.theory π s V
  let B := classicalTheory (Over π s) V
  have h₁ := A.homotopy A (h.liftedPrism s) n
  have h₂ := B.homotopy B (h.sweptPrism s) n
  rw [A.induce_comp B,A.induce_ident] at h₁
  rw [B.induce_comp A,B.induce_ident] at h₂
  exact ⟨Function.LeftInverse.injective (f := Lift.restrict π s V n)
    (g := B.induce A (h.intoLifts s) n) (fun x => LinearMap.congr_fun h₂ x),
    Function.RightInverse.surjective (f := Lift.restrict π s V n)
      (g := B.induce A (h.intoLifts s) n) (fun x => LinearMap.congr_fun h₁ x)⟩

end Monodromy.Singular.Fib.SerreLifting
