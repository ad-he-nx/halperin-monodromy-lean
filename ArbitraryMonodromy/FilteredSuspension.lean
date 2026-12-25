module

public import ArbitraryMonodromy.FilteredSphere
public import ArbitraryMonodromy.SuspensionCover
public import ArbitraryMonodromy.CircleDouble
public import ArbitraryMonodromy.DescendSphereModel
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! The suspension of the doubling map of the additive circle.
The natural connecting isomorphism transfers the action on the
first cohomology of the circle to degree two of its suspension. -/

noncomputable section
namespace Monodromy.Singular
universe u
variable {k : Type u} [Field k]

namespace Circle
open MappingTorus

def isoCircle (k : Type u) [Field k] (n : ℕ) : H k _root_.Circle n ≃ₗ[k] H k Base n :=
  homotopyEquiv (ModuleCat.of k k) (AddCircle.homeomorphCircle (T:=1) one_ne_zero).toHomotopyEquiv n

def top (k : Type u) [Field k] : H k Base 1 ≃ₗ[k] k :=
  (isoCircle k 1).symm.trans (Sphere.top k 0 _root_.Complex.finrank_real_complex)

theorem higher (k : Type u) [Field k] (n : ℕ) : Subsingleton (H k Base (n+2)) := by
  have : Subsingleton (H k _root_.Circle (n+2)) :=
    Sphere.positive k 0 _root_.Complex.finrank_real_complex (n+1) (by omega)
  exact (isoCircle k (n+2)).surjective.subsingleton

end Circle

namespace Suspension
variable {X : Type} [TopologicalSpace X]

theorem acyclic (k : Type u) [Field k] : MV.Acyclic k (U X) (V X) :=
  MV.acyclic k openU openV cover

section
variable [Nonempty X]
local instance : ContractibleSpace (U X) := coneU
local instance : ContractibleSpace (V X) := coneV

def shift (k : Type u) [Field k] (X : Type) [TopologicalSpace X] [Nonempty X] (n : ℕ) :
    H k X (n+1) ≃ₗ[k] H k (Space X) (n+2) :=
  MV.suspensionEquiv (acyclic k) equator n

lemma shift_map (f : C(X,X)) (n : ℕ) (x : H k X (n+1)) :
    shift k X n (mapH k f (n+1) x) = mapH k (map f) (n+2) (shift k X n x) :=
  MV.suspension_natural (acyclic k) equator n (map f) f (mapU f) (mapV f) (comm f) x

end

theorem first [PathConnectedSpace X] (k : Type u) [Field k] : Subsingleton (H k (Space X) 1) := by
  have := coneU (X:=X)
  have := coneV (X:=X)
  exact MV.suspension_one (acyclic k) equator

namespace Double
open MappingTorus
local instance : PathConnectedSpace Base := Circle.connected

abbrev Space₂ := Space Base

def dbl : C(Space₂,Space₂) := map Circle.twice

theorem connected : PathConnectedSpace Space₂ := Suspension.connected

def top (k : Type u) [Field k] : H k Space₂ 2 ≃ₗ[k] k :=
  (shift k Base 0).symm.trans (Circle.top k)

theorem vanish (k : Type u) [Field k] (i : ℕ) (h : i+1 ≠ 2) :
    Subsingleton (H k Space₂ (i+1)) := by
  match i with
  | 0 => exact first (X:=Base) k
  | 1 => exact (h rfl).elim
  | n+2 =>
    have := Circle.higher k n
    exact (shift k Base (n+1)).surjective.subsingleton

theorem twice_action (x : H k Space₂ 2) : mapH k dbl 2 x = x+x := by
  obtain ⟨y,rfl⟩ := (shift k Base 0).surjective x
  exact (shift_map Circle.twice 0 y).symm.trans (by rw [Circle.twice_action,map_add])

local instance : PathConnectedSpace Space₂ := connected

def model (k : Type u) [Field k] : Fib.Model k Space₂ (Fib.Sphere.Ring k) :=
  Fib.Sphere.model (top k) (vanish k)

theorem complete_intersection (k : Type u) [Field k] : WeightedCI (model k).grade :=
  Fib.Sphere.complete_intersection (top k) (vanish k)

theorem even (k : Type u) [Field k] : ∀ i, Odd i → (model k).grade i = ⊥ :=
  Fib.Sphere.even (top k) (vanish k)

end Double
end Suspension

end Monodromy.Singular
