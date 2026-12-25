module

public import ArbitraryMonodromy.FilteredSequence

@[expose] public section

/-! Filtered cochain maps act on the spectral sequence, including
compatibility with the canonical isomorphisms through homology. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

open CategoryTheory.Category

@[ext]
structure Hom (A D : Filtered.{u,v} k) where
  map : A.C →ₗ[k] D.C
  comm : ∀ x, map (A.d x) = D.d (map x)
  filt : ∀ {p n x}, x ∈ A.F p n → map x ∈ D.F p n

instance : Category (Filtered.{u,v} k) where
  Hom := Hom
  id _ := ⟨LinearMap.id,fun _ => rfl,fun h => h⟩
  comp f g := ⟨g.map.comp f.map,fun x => by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.comm,g.comm],
    fun h => g.filt (f.filt h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {A D : Filtered.{u,v} k} (f : Hom A D) (r : ℤ) (i : Index)
namespace Hom

lemma map_Z (x : A.Z r i) : f.map x.val ∈ D.Z r i := by
  obtain ⟨hx,hd⟩ := memZ.mp x.property
  exact memZ.mpr ⟨f.filt hx,by rw [← f.comm]; exact f.filt hd⟩

lemma map_B {x : A.C} (hx : x ∈ A.B r i) : f.map x ∈ D.B r i := by
  obtain ⟨y,hy,h⟩ := memB.mp hx
  exact memB.mpr ⟨_,f.filt hy,by rw [← f.comm,← map_sub]; exact f.filt h⟩

def onE : A.E r i →ₗ[k] D.E r i :=
  (A.N r i).mapQ (D.N r i)
    ((f.map.comp (A.Z r i).subtype).codRestrict (D.Z r i) (map_Z f r i))
    (fun _ hx => map_B f r i hx)

lemma onE_cl (x : A.Z r i) :
    onE f r i (A.cl r i x) = D.cl r i ⟨f.map x.val, map_Z f r i x⟩ := rfl

lemma onE_comm (j : Index) (h : Rel r i j) (x : A.E r i) :
    D.δ h (onE f r i x) = onE f r j (A.δ h x) := by
  obtain ⟨z,rfl⟩ := repr x
  rw [onE_cl,δ_cl,δ_cl,onE_cl]
  exact congrArg (D.cl r j) (Subtype.ext (f.comm _).symm)

def onPage : A.page r ⟶ D.page r where
  f i := ModuleCat.ofHom (onE f r i)
  comm' i j h := by
    change ModuleCat.ofHom _ ≫ D.arrow r i j = A.arrow r i j ≫ ModuleCat.ofHom _
    rw [arrow_eq D h,arrow_eq A h]
    exact ModuleCat.hom_ext (LinearMap.ext (onE_comm f r i j h))

abbrev onSC : A.sc r i ⟶ D.sc r i :=
  (HomologicalComplex.shortComplexFunctor _ _ i).map (onPage f r)

lemma natural (x : A.Z (r+1) i) :
    (HomologicalComplex.homologyMap (onPage f r) i).hom (A.transition r i x) =
    D.transition r i ⟨f.map x.val,map_Z f (r+1) i x⟩ := by
  apply (ModuleCat.mono_iff_injective (D.sc r i).homologyι).mp inferInstance
  exact (project_map _ _ (A.sc_cycle r i) (onSC f r i) x).trans
    (project_apply _ _ (D.sc_cycle r i) ⟨f.map x.val,map_Z f (r+1) i x⟩).symm

lemma natural' :
    HomologicalComplex.homologyMap (onPage f r) i ≫ (D.iso r i).hom =
      (A.iso r i).hom ≫ (onPage f (r+1)).f i := by
  rw [← cancel_epi (A.iso r i).inv,← assoc,Iso.inv_hom_id_assoc,← cancel_mono (D.iso r i).inv,
    assoc,Iso.hom_inv_id,comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := repr (A := A) (r := r+1) (i := i) x
  exact natural f r i y

def onSequence (r₀ : ℤ) : A.sequence r₀ ⟶ D.sequence r₀ where
  hom r _ := onPage f r
  comm r r' i eq _ := by subst r'; exact natural' f r i

end Hom

def functor (r₀ : ℤ := 2) :
    Filtered.{u,v} k ⥤ CohomologicalSpectralSequence (ModuleCat.{v} k) r₀ where
  obj A := A.sequence r₀
  map f := Hom.onSequence f r₀
  map_id A := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := repr (A := A) (r := r) (i := i) x
    rfl
  map_comp {A D G} f g := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := repr (A := A) (r := r) (i := i) x
    rfl

end Monodromy.Filtered
