module

public import ArbitraryMonodromy.SingularLiftMap
public import ArbitraryMonodromy.SingularRetraction

@[expose] public section

/-! The fibre over the first vertex inside the simplicial lifts. -/

noncomputable section
namespace Monodromy.Singular.Lift
open Convexity Fib Semi
universe v w
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {p n : ℕ} (π : C(Y,X)) (s : Simplex X p)

lemma incl_injective (n : ℕ) : Function.Injective (incl (π := π) (s := s) (n := n)) := by
  intro a b h
  have he (x : Delta n) := DFunLike.congr_fun h x
  apply Lift.ext
  · apply OrderHom.ext
    funext i
    have e : StdSimplex.map a.θ (StdSimplex.single (R := ℝ) i) =
        StdSimplex.map b.θ (StdSimplex.single i) :=
      congrArg (fun z : Over π s => z.val.1) (he (StdSimplex.single i))
    rw [StdSimplex.map_single,StdSimplex.map_single] at e
    exact StdSimplex.single_injective e
  · exact ContinuousMap.ext fun x => congrArg (fun z : Over π s => z.val.2) (he x)

def fromFibre (a : Simplex (fibre π (s (first p))) n) : Lift π s n where
  θ := OrderHom.const _ 0
  σ := ⟨fun x => (a x).val,by fun_prop⟩
  eqn := by
    apply ContinuousMap.ext
    intro x
    change π (a x).val = s (StdSimplex.map (fun _ => 0) x)
    rw [StdSimplex.map_const]
    exact (a x).property

lemma incl_fromFibre (a : Simplex (fibre π (s (first p))) n) :
    (fromFibre π s a).incl = (Fib.incl π s (first p) rfl).comp a := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact StdSimplex.map_const x 0

def fromVertex : Semi.Map (singular (fibre π (s (first p)))) (semi π s) where
  app x := fromFibre π s x
  face _ _ := rfl

end Monodromy.Singular.Lift
