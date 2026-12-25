module

public import ArbitraryMonodromy.DescendFiltered
public import ArbitraryMonodromy.FilteredMap

@[expose] public section

/-! The filtered cochains and their spectral sequence are functorial
in the local system of coefficients. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


namespace Filtration
variable {D} (P : D.Filtration)

def filteredMap (f : L ⟶ M) : Filtered.Hom (P.filtered L) (P.filtered M) where
  map := D.totalMap f
  comm x := (D.diff_map f x).symm
  filt := P.space_map f

def complexes : System k X ⥤ Filtered.{u,w} k where
  obj := P.filtered
  map f := P.filteredMap f
  map_id L := by
    apply Filtered.Hom.ext
    apply LinearMap.ext
    intro x
    change D.Total _ at x
    change D.totalMap (𝟙 L) x = x
    funext j
    rw [D.totalMap_apply,CategoryTheory.Functor.map_id,ModuleCat.hom_id]
    rfl
  map_comp f g := by
    apply Filtered.Hom.ext
    apply LinearMap.ext
    intro x
    change D.Total _ at x
    change D.totalMap (f ≫ g) x = D.totalMap g (D.totalMap f x)
    funext j
    rw [D.totalMap_apply,CategoryTheory.Functor.map_comp,ModuleCat.hom_comp]
    rfl

/-- The actual mathlib spectral sequence beginning with E₂. -/
def sequence : LocalSystems.Sequence.{u,v,w} k X :=
  P.complexes ⋙ Filtered.functor 2

end Filtration
end Monodromy.LocalSystems.CochainData
