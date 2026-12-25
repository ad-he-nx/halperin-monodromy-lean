module

public import ArbitraryMonodromy.SingularTorusLifting
public import ArbitraryMonodromy.SingularTorusFibre
public import ArbitraryMonodromy.SingularRetraction

@[expose] public section

/-! Mapping-torus monodromy on actual singular fibre cohomology. On
going around the base j times the points are carried by φ^j. Cohomology
is contravariant, so the resulting transport is pullback by φ^(-j). -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open Fib CategoryTheory
open scoped unitInterval
universe u v
variable {Z : Type u} [TopologicalSpace Z] (φ : Z ≃ₜ Z)
    {k : Type v} [Field k] {n : ℕ}

def turn (j : ℤ) : Path (0 : Base) 0 where
  toFun t := ((j * (t:ℝ) : ℝ) : Base)
  continuous_toFun := (AddCircle.continuous_mk' _).comp
    (continuous_const.mul continuous_subtypeVal)
  source' := by simp
  target' := by
    change ((j * (1:ℝ) : ℝ) : Base) = 0
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨j,by simp⟩

abbrev loop (j : ℤ) : FundamentalGroupoid.mk (0 : Base) ⟶ FundamentalGroupoid.mk (0 : Base) :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (turn j))

abbrev cylinder (j : ℤ) := Over (proj φ) (turn j).toContinuousMap
abbrev left (j : ℤ) := incl (proj φ) (turn j).toContinuousMap 0 (turn j).source
abbrev right (j : ℤ) := incl (proj φ) (turn j).toContinuousMap 1 (turn j).target

def across (j : ℤ) : ContinuousMap.Homotopy
    ((left φ j).comp (sectionZero φ))
    ((right φ j).comp ((sectionZero φ).comp (φ^j).toContinuousMap)) where
  toFun p := ⟨(p.1,mk φ ((j:ℝ)*p.1,p.2)),rfl⟩
  continuous_toFun := (continuous_fst.prodMk ((quotient_map φ).continuous.comp
    (show Continuous (fun p : I × Z => ((j:ℝ)*p.1,p.2)) by fun_prop))).subtype_mk _
  map_zero_left z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change mk φ ((j:ℝ)*0,z) = mk φ (0,z)
    rw [mul_zero]
  map_one_left z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change mk φ ((j:ℝ)*1,z) = mk φ (0,(φ^j) z)
    apply (mk_eq φ).mpr
    exact ⟨j,Prod.ext (by change (j:ℝ)*1-j = 0; ring) rfl⟩

lemma pull (j : ℤ) (x : H k (cylinder φ j) n) :
    mapH k (sectionZero φ) n (mapH k (left φ j) n x) =
      mapH k (φ^j).toContinuousMap n
        (mapH k (sectionZero φ) n (mapH k (right φ j) n x)) := by
  have he := induce_homotopic (ModuleCat.of k k) (f := (left φ j).comp (sectionZero φ))
    (g := (right φ j).comp ((sectionZero φ).comp (φ^j).toContinuousMap)) ⟨across φ j⟩ n
  rw [induce_comp,induce_comp,induce_comp] at he
  exact LinearMap.congr_fun he x

lemma cancel (j : ℤ) (x : H k Z n) :
    mapH k (φ^(-j)).toContinuousMap n (mapH k (φ^j).toContinuousMap n x) = x := by
  have he : (φ^j).toContinuousMap.comp (φ^(-j)).toContinuousMap = ContinuousMap.id Z := by
    apply ContinuousMap.ext
    intro z
    change (φ^j) ((φ^(-j)) z) = z
    rw [← Homeomorph.mul_apply,← zpow_add,add_neg_cancel,zpow_zero]
    rfl
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,he,induce_id,LinearMap.id_apply]

theorem monodromy (j : ℤ) (x : H k (fibre (proj φ) 0) n) :
    mapH k (sectionZero φ) n (((serre φ).condition k).move (loop j) n x) =
      mapH k (φ^(-j)).toContinuousMap n (mapH k (sectionZero φ) n x) := by
  let c := (serre φ).condition k
  obtain ⟨y,rfl⟩ := (c.line_at (turn j).toContinuousMap 0 (turn j).source n).2 x
  change mapH k (sectionZero φ) n (c.transport (turn j) n
    (mapH k (left φ j) n y)) =
    mapH k (φ^(-j)).toContinuousMap n (mapH k (sectionZero φ) n (mapH k (left φ j) n y))
  rw [pull φ j y,cancel]
  exact congrArg (mapH k (sectionZero φ) n) (c.transport_restrict (turn j) y)

theorem realize (x : H k (fibre (proj φ) 0) n) :
    mapH k (sectionZero φ) n (((serre φ).condition k).move (loop (-1)) n x) =
      mapH k φ.toContinuousMap n (mapH k (sectionZero φ) n x) := by
  rw [monodromy,neg_neg,zpow_one]

end Monodromy.Singular.MappingTorus
