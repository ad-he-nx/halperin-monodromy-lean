module

public import ArbitraryMonodromy.SingularHopfForms
public import ArbitraryMonodromy.SingularHopfFold
public import ArbitraryMonodromy.DescendPinch
public import ArbitraryMonodromy.FilteredWedgeCohomology

@[expose] public section

/-! Additivity of the rational Hopf invariant. The two inclusions
detect the class on the wedge. The pinch map then pulls it back to
the sum of the classes on the two spheres. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Sphere
open scoped Topology

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

lemma wedge (n : ℕ) : Vanishing (W (pt n)) n :=
  wedge_low (pt n) n (sphere_dimension n)

lemma first_restrict (a b : H ℚ (S n) (n+2)) :
    mapH ℚ (in₀ (pt n)) _ (mapH ℚ (out₀ n) _ a + mapH ℚ (out₁ n) _ b) = a := by
  rw [map_add]
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,← LinearMap.comp_apply,← induce_comp]
  change mapH ℚ (ContinuousMap.id (S n)) _ a +
    mapH ℚ (ContinuousMap.const (S n) (pt n)) _ b = a
  rw [constant_positive,add_zero,mapH,induce_id,LinearMap.id_apply]

lemma second_restrict (a b : H ℚ (S n) (n+2)) :
    mapH ℚ (in₁ (pt n)) _ (mapH ℚ (out₀ n) _ a + mapH ℚ (out₁ n) _ b) = b := by
  rw [map_add]
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,← LinearMap.comp_apply,← induce_comp]
  change mapH ℚ (ContinuousMap.const (S n) (pt n)) _ a +
    mapH ℚ (ContinuousMap.id (S n)) _ b = b
  rw [constant_positive,zero_add,mapH,induce_id,LinearMap.id_apply]

lemma sum_pinch (a b : H ℚ (S n) (n+2)) :
    mapH ℚ (pinch n) _ (mapH ℚ (out₀ n) _ a + mapH ℚ (out₁ n) _ b) = a+b := by
  rw [map_add]
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,← LinearMap.comp_apply,← induce_comp,
    induce_homotopic _ (pinch_out₀ n),induce_homotopic _ (pinch_out₁ n),induce_id]
  rfl

variable [SimplyConnectedSpace X]

theorem additive (p q : ↥(GenLoop (Fin (n+2)) X x)) (v : (minimalForms X).Q (n+2)) :
    operation (sphere_low n) (sphereMap (GenLoop.transAt 0 p q)) v =
      operation (sphere_low n) (sphereMap p) v + operation (sphere_low n) (sphereMap q) v := by
  obtain ⟨f,hp,hq⟩ := glue_wedge (pt n) (sphereMap p) (sphereMap q)
    ((sphereMap_pt p).trans (sphereMap_pt q).symm)
  let a := operation (sphere_low n) (sphereMap p) v
  let b := operation (sphere_low n) (sphereMap q) v
  have he : operation (wedge n) f v = mapH ℚ (out₀ n) _ a + mapH ℚ (out₁ n) _ b := by
    apply wedge_joint (pt n) n (sphere_dimension n)
    · rw [natural _ (sphere_low n),hp,first_restrict]
    · rw [natural _ (sphere_low n),hq,second_restrict]
  rw [← pinch_comp f p q hp hq,← natural (wedge n) (sphere_low n),he,sum_pinch]

end Monodromy.PL.Hopf
