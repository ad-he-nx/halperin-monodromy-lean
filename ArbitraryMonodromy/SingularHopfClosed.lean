module

public import ArbitraryMonodromy.SingularHopfForms

@[expose] public section

/-! For indecomposables represented by cocycles the Hopf invariant
is ordinary pullback of the cohomology class. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder DGA.Minimal
variable {A C : DGA ℚ} {n : ℕ}

lemma hopf_closed (hc : C.unit ≠ 0) (ha : Low A n) (f : (limit C).Hom A)
    (z : (limit C).Z (n+2)) :
    hopf hc ha f (((limit C).decomposable (n+2)).mkQ z.val) =
      f.mapH _ ((limit C).toH (n+2) z) := by
  obtain ⟨a,v,he⟩ := Minimal.split C z.val
  have hh : ((limit C).decomposable (n+2)).mkQ
      ((inclusion C n).map (n+2) a) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact old_product C a
  have hv : ((limit C).decomposable (n+2)).mkQ z.val = indecomposables C n v := by
    rw [← he,map_add,hh,zero_add]
    rfl
  have hd : (model C n).d _ a + (generators C n).δ v = 0 := by
    apply inclusion_inj C n (n+3)
    rw [map_add,Hom.map_d,← generator_d,← map_add,he,DGA.closed_of_mem,map_zero]
  let w := witness hc ha f
  rw [hv,hopf,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,Hom.mapH_toH]
  apply w.evaluate v (-w.L.map _ a)
  · rw [map_neg,← w.L.map_d,← map_neg,neg_eq_of_add_eq_zero_right hd]
  · rw [Hom.mapZ_val,← he,map_add,map_neg,w.commute,sub_neg_eq_add]
    exact add_comm _ _

end Monodromy.PL.DGA.Pairing

namespace Monodromy.PL.Hopf
open Singular
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] {n : ℕ}

theorem operation_closed (h : Vanishing Y n) (f : C(Y,X)) (z : (minimalForms X).Z (n+2)) :
    operation h f (((minimalForms X).decomposable (n+2)).mkQ z.val) =
      mapH ℚ f _ (minimalH X (n+2) ((minimalForms X).toH (n+2) z)) := by
  refine (congrArg (rational Y (n+2)) (DGA.Pairing.hopf_closed
    (rational_connected X).unit_ne (low h) (pull f) z)).trans ?_
  rw [pull,DGA.Hom.mapH_comp,LinearMap.comp_apply,rational_natural]
  rfl

end Monodromy.PL.Hopf
