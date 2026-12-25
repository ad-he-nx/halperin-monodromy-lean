module

public import ArbitraryMonodromy.DescendRelativeRead

@[expose] public section

/-! A map over the base acts on the filtered complex and commutes
with restriction to the simplicial lifts of a simplex. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered SerreLifting Finset
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {n p q : ℕ}

structure OverEnd (π : C(Y,X)) where
  f : C(Y,Y)
  eqn : ∀ y, π (f y) = π y

namespace OverEnd
variable (F : OverEnd π)

def vert (x : X) : C(fibre π x,fibre π x) where
  toFun y := ⟨F.f y.val,(F.eqn _).trans y.property⟩

def top {U : Type} [TopologicalSpace U] (s : C(U,X)) : C(Over π s,Over π s) where
  toFun a := ⟨(a.val.1,F.f a.val.2),(F.eqn _).trans a.property⟩

lemma act_restrict {U : Type} [TopologicalSpace U] (s : C(U,X)) (u : U)
    {x : X} (e : s u = x) (z : H k (Over π s) n) :
    mapH k (incl π s u e) n (mapH k (F.top s) n z) =
      mapH k (F.vert x) n (mapH k (incl π s u e) n z) := by
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,← LinearMap.comp_apply,← induce_comp]
  rfl

lemma move (h : Condition k π) {x y : FundamentalGroupoid X} (g : x ⟶ y)
    (z : H k (fibre π x.as) n) :
    h.move g n (mapH k (F.vert x.as) n z) = mapH k (F.vert y.as) n (h.move g n z) := by
  obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x.as y.as from g)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk a) = g at ha
  subst g
  obtain ⟨w,rfl⟩ := (h.line_at a.toContinuousMap 0 a.source n).surjective z
  change h.transport a n _ = mapH k (F.vert y.as) n (h.transport a n _)
  rw [← F.act_restrict,h.transport_restrict,h.transport_restrict,F.act_restrict]

def action (k : Type) [Field k] : Filtered.Hom (T k π) (T k π) where
  map := {
    toFun x n := Scalar.res F.f (x n)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm x := by
    funext j
    cases j with
    | zero => rfl
    | succ n => exact (Scalar.d_res (k := k) (n := n) F.f (x n)).symm
  filt {p n x} hx := by
    intro i
    obtain ⟨e,g⟩ := (mem_F π).mp hx i
    constructor
    · intro s m hm hs
      exact e (F.f.comp s) m hm
        (by rwa [show π.comp (F.f.comp s) = π.comp s from ContinuousMap.ext fun _ => F.eqn _])
    · intro h
      exact congrArg (Scalar.res (k := k) (n := i) F.f) (g h)

variable {s : Simplex X p}

def push (a : Lift π s n) : Lift π s n :=
  ⟨a.θ,F.f.comp a.σ,(show π.comp (F.f.comp a.σ) = π.comp a.σ from
    ContinuousMap.ext fun _ => F.eqn _).trans a.eqn⟩

lemma d_push (x : Lift π s n → k) :
    Lift.d π s (ModuleCat.of k k) n (x ∘ F.push) =
      (Lift.d π s (ModuleCat.of k k) n x) ∘ F.push := by
  funext a
  rw [Function.comp_apply,Lift.d_apply,Lift.d_apply]
  rfl

lemma exact_push {x : Lift π s n → k}
    (hx : Lift.RelExact (V := ModuleCat.of k k) x) :
    Lift.RelExact (V := ModuleCat.of k k) (x ∘ F.push) := by
  cases n with
  | zero =>
    rw [Lift.RelExact] at hx
    rw [hx]
    rfl
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y ∘ F.push,fun a e => hy (F.push a) e,F.d_push y⟩

lemma inflate_push (x : Lift π s q → k) :
    Lift.baseCup π s (ModuleCat.of k k) rfl (x ∘ F.push) =
      (Lift.baseCup π s (ModuleCat.of k k) (show p+q=p+q from rfl) x) ∘ F.push := by
  funext a
  rw [Function.comp_apply,Lift.baseCup_apply,Lift.baseCup_apply]
  rfl

end OverEnd
end Monodromy.Singular.Fib
