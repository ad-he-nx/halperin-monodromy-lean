module

public import ArbitraryMonodromy.SingularOcticDescent
public import ArbitraryMonodromy.DescendOrbitCover
public import ArbitraryMonodromy.CircleLift

@[expose] public section

/-! The two-set cover required for finite-quotient cohomology. Positive
cohomology on the branch neighbourhoods vanishes because their deformation
retracts are discrete. -/

noncomputable section
namespace Monodromy.Singular.Octic

theorem connected : PathConnectedSpace X := by
  have := Circle.connected
  exact quotient_map.surjective.pathConnectedSpace q.continuous

theorem discrete_positive (k : Type*) [Field k] (Y : Type*) [TopologicalSpace Y]
    [DiscreteTopology Y] (n : ℕ) : Subsingleton (H k Y (n+1)) := by
  let L := constant Y (ModuleCat.of k k)
  have hz (x : H k Y (n+1)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (Singular.D k Y).onto (n+1) L x
    obtain ⟨y,hy,he⟩ := (data k Y).normal_representative z
    apply Eq.trans he.symm
    apply Eq.trans _ (map_zero ((Singular.D k Y).toH (n+1) L))
    apply congrArg ((Singular.D k Y).toH (n+1) L)
    apply Subtype.ext
    funext σ
    have := contractible (n+1)
    exact normal_zero_of_factors hy (σ := σ) (m := 0)
      ⟨ContinuousMap.const _ (σ (first _)),OrderHom.const _ 0,
        ContinuousMap.ext fun t => σ.continuous.isConst_of_preconnectedSpace _ _⟩
      (Nat.succ_pos n)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem covers : Orbit.Cover ℚ G q U V where
  onto := quotient_map.surjective
  fibres := fibres
  first_open := openU
  second_open := openV
  cover := cover
  lift := covering Set.Subset.rfl
  down n := by
    have := discrete_positive ℚ B n
    exact (homotopyEquiv (ModuleCat.of ℚ ℚ) downstairs (n+1)).surjective.subsingleton
  up n := by
    have := discrete_positive ℚ D n
    exact (homotopyEquiv (ModuleCat.of ℚ ℚ) upstairs (n+1)).surjective.subsingleton
  path := path

theorem invariant {n : ℕ} (x : H ℚ T n) :
    (∀ g : G, mapH ℚ (Orbit.action g) n x = x) ↔
      mapH ℚ rot.toContinuousMap n x = x := by
  constructor
  · intro h
    exact h ⟨rot,Subgroup.mem_zpowers rot⟩
  · intro h g
    obtain ⟨m,_,he⟩ := powers g
    have hp (i : ℕ) : mapH ℚ (rot ^ i).toContinuousMap n x = x := by
      induction i with
      | zero =>
        rw [pow_zero]
        exact LinearMap.congr_fun (induce_id (ModuleCat.of ℚ ℚ) T n) x
      | succ i ih =>
        rw [pow_succ]
        change induce _ ((rot^i).toContinuousMap.comp rot.toContinuousMap) n x = x
        rw [induce_comp,LinearMap.comp_apply,ih]
        exact h
    change mapH ℚ g.val.toContinuousMap n x = x
    rw [← he,hp]

end Monodromy.Singular.Octic
