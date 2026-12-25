module

public import ArbitraryMonodromy.FilteredPage

@[expose] public section

/-! A concrete API for the canonical class of a family of cycles in
the homology of a short complex of vector spaces. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable (S : ShortComplex (ModuleCat.{v} k))
    {U : Type v} [AddCommGroup U] [Module k U]
    (f : U →ₗ[k] S.X₂) (hf : ∀ x, S.g.hom (f x) = 0)

def toCycles : U →ₗ[k] S.cycles :=
  S.moduleCatCyclesIso.inv.hom.comp (f.codRestrict (LinearMap.ker S.g.hom) hf)

lemma toCycles_apply (x : U) : S.iCycles.hom (toCycles S f hf x) = f x :=
  S.moduleCatCyclesIso_inv_iCycles_apply ⟨f x,hf x⟩

def project : U →ₗ[k] S.homology :=
  S.homologyπ.hom.comp (toCycles S f hf)

lemma project_apply (x : U) : S.homologyι.hom (project S f hf x) =
    S.pOpcycles.hom (f x) := by
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.homology_π_ι) (toCycles S f hf x)
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,
    toCycles_apply] at he
  exact he

lemma project_zero (x : U) : project S f hf x = 0 ↔
    ∃ z, S.f.hom z = f x := by
  have inj := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [← inj.eq_iff]
  change S.homologyι.hom (project S f hf x) = S.homologyι.hom 0 ↔ _
  rw [project_apply,map_zero]
  exact S.moduleCat_pOpcycles_eq_zero_iff _

lemma project_surj (surj : ∀ y, S.g.hom y = 0 → ∃ x, f x = y) :
    Function.Surjective (project S f hf) := by
  intro z
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance z
  have hz : S.g.hom (S.iCycles.hom y) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.iCycles_g) y
  obtain ⟨x,hx⟩ := surj _ hz
  refine ⟨x,?_⟩
  have he : toCycles S f hf x = y := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    exact (toCycles_apply S f hf x).trans hx
  exact congrArg S.homologyπ.hom he

lemma project_map {T : ShortComplex (ModuleCat.{v} k)} (φ : S ⟶ T) (x : U) :
    T.homologyι.hom ((ShortComplex.homologyMap φ).hom (project S f hf x)) =
      T.pOpcycles.hom (φ.τ₂.hom (f x)) := by
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.π_homologyMap_ι φ))
    (toCycles S f hf x)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,toCycles_apply] at he
  exact he

end Monodromy.Filtered
