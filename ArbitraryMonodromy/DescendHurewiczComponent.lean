module

public import ArbitraryMonodromy.DescendLoopHomeo

@[expose] public section

/-! The components of the constant maps in the cubical loop spaces
are themselves iterated connected components of based loop spaces. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open LoopOps
open scoped Topology
variable {X : Type} [TopologicalSpace X] (x : X) (m : ℕ)

abbrev Component (x : X) (m : ℕ) := ↥(pathComponent (basepoint x m))
abbrev point (x : X) (m : ℕ) : Component x m := root (basepoint x m)

instance (x : X) (m : ℕ) : PathConnectedSpace (Component x m) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

def componentInitial [PathConnectedSpace X] : Component x 0 ≃ₜ X := by
  have := (initial x).symm.pathConnectedSpace
  have e : pathComponent (basepoint x 0) = Set.univ :=
    Set.eq_univ_of_forall (fun z => PathConnectedSpace.joined _ z)
  exact (Homeomorph.setCongr e).trans ((Homeomorph.Set.univ _).trans (initial x))

lemma successor_point : successor x m (basepoint x (m+1)) = Path.refl (basepoint x m) := by
  apply Path.ext
  funext t
  exact Subtype.ext rfl

def componentNext : Component x (m+1) ≃ₜ K (point x m) := by
  refine Homeomorph.trans ?_ (K_component (basepoint x m)).symm
  exact (successor x m).subtype fun z => by
    change Joined (basepoint x (m+1)) z ↔ successor x m z ∈ K (basepoint x m)
    rw [mem_K,joined_equiv (successor x m) _ _,successor_point]

def componentPi : π_ (m+1) X x ≃* FundamentalGroup (Component x m) (point x m) :=
  (groupEquiv x m).trans (componentGroup (basepoint x m)).symm

lemma componentCentral [SimplyConnectedSpace X] : Central (point x m) := by
  apply central_component
  cases m with
  | zero => exact central_congr (initial x) _ (simple _)
  | succ m =>
    apply central_congr (successor x m)
    rw [successor_point]
    exact double _

def degreeOneComponent (k : Type) [Field k] :
    H k (Component x m) 1 ≃ₗ[k] (Additive (π_ (m+1) X x) →+ k) :=
  (Scalar.degree_one k (point x m)).trans (functionalCongr k (componentPi x m))

end Monodromy.Singular.Hurewicz
