module

public import ArbitraryMonodromy.SingularHopfSection
public import ArbitraryMonodromy.SingularAtlas

@[expose] public section

/-! Local trivializations of the Hopf fibration, the resulting disk
lifting property and the identification of every fibre with the circle. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf
open Singular.Fib
variable {ι : Type} [Fintype ι] (i : ι)

def chart : Bundle.Trivialization T (proj ι) where
  toFun v := (proj ι v,angle (sectionAt i (proj ι v)) v)
  invFun x := act x.2 (sectionAt i x.1)
  source := proj ι ⁻¹' domain i
  target := domain i ×ˢ Set.univ
  map_source' _ hv := ⟨hv,Set.mem_univ _⟩
  map_target' x hx := by
    change proj ι (act _ _) ∈ domain i
    rw [act_proj,proj_sectionAt]
    exact hx.1
  left_inv' v _ := act_angle (proj_sectionAt i _).symm
  right_inv' x _ := by
    rw [act_proj,proj_sectionAt,angle_act]
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hp : Continuous fun x : proj ι ⁻¹' domain i => proj ι x.val :=
      (proj ι).continuous.comp continuous_subtypeVal
    exact hp.prodMk (continuous_angle
      ((continuous_sectionAt i).comp_continuous hp (fun x => x.property))
        continuous_subtypeVal (fun x => (proj_sectionAt i _).symm))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_act.comp ((continuous_snd.comp continuous_subtypeVal).prodMk
      ((continuous_sectionAt i).comp_continuous (continuous_fst.comp continuous_subtypeVal)
        (fun x => x.property.1)))
  open_source := (open_domain i).preimage (proj ι).continuous
  open_target := (open_domain i).prod isOpen_univ
  baseSet := domain i
  open_baseSet := open_domain i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def atlas (ι : Type) [Fintype ι] : Atlas (proj ι) T where
  chart l := chart (exists_domain l).choose
  mem l := (exists_domain l).choose_spec

theorem disk (ι : Type) [Fintype ι] : DiskLifting (proj ι) := (atlas ι).disk

def circle (ι : Type) [Fintype ι] (l : Lines ι) : T ≃ₜ fibre (proj ι) l where
  toFun c := ⟨act c (representative l),(act_proj _ _).trans (proj_rep l)⟩
  invFun v := angle (representative l) v.val
  left_inv c := angle_act _ c
  right_inv v := Subtype.ext (act_angle (v.property.trans (proj_rep l).symm))
  continuous_toFun := (continuous_act.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  continuous_invFun := continuous_angle continuous_const continuous_subtypeVal
    (fun v => v.property.trans (proj_rep l).symm)

end Monodromy.Projective.PU.Hopf
