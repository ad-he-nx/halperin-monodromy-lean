module

public import ArbitraryMonodromy.FilteredDiskEdge
public import ArbitraryMonodromy.SerreTheorems

@[expose] public section

/-! The second page in intrinsic notation. The fibre factor of the
tensor product is the ordinary cohomology of each actual fibre, with
transport along paths. No choice of a cohomology algebra occurs in
the statement of the comparison. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems CategoryTheory CategoryTheory.Category TensorProduct Pages
universe u v
variable {k : Type u} [Field k] {B : Type v} [TopologicalSpace B]

namespace Coefficients

abbrev tensor (L R : System k B) : System k B where
  obj x := ModuleCat.of k (L.obj x ⊗[k] R.obj x)
  map f := ModuleCat.ofHom (TensorProduct.map (L.map f).hom (R.map f).hom)
  map_id x := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change TensorProduct.map _ _ _ = _
    rw [map_tmul,L.map_id,R.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change TensorProduct.map (L.map (f ≫ g)).hom (R.map (f ≫ g)).hom (m ⊗ₜ[k] a) =
      TensorProduct.map (L.map g).hom (R.map g).hom
        (TensorProduct.map (L.map f).hom (R.map f).hom (m ⊗ₜ[k] a))
    rw [map_tmul,map_tmul,map_tmul,L.map_comp,R.map_comp]
    rfl

def change {L L' : System k B} (f : L ⟶ L') (R : System k B) :
    tensor L R ⟶ tensor L' R where
  app x := ModuleCat.ofHom (TensorProduct.map (f.app x).hom (LinearMap.id : R.obj x →ₗ[k] _))
  naturality x y g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality g)) m
    exact congrArg (fun z => z ⊗ₜ[k] (R.map g).hom a) e

end Coefficients

variable {E : Type u} [TopologicalSpace E] {π : C(E,B)}
    {A : FundamentalGroupoid B → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]

namespace Bundle
variable (M : Bundle π k A) (h : Condition k π)

def intrinsic (L : System k B) (n : ℕ) :
    Coefficients.tensor L (h.row n) ≅ (M.toFibre h).row L n :=
  NatIso.ofComponents (fun x =>
    (TensorProduct.congr (LinearEquiv.refl k (L.obj x)) ((M x).degree n)).toModuleIso) (by
      intro x y g
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro m a
      change ((L.map g).hom m ⊗ₜ[k] (M y).degree n (h.move g n a)) =
        ((L.map g).hom m ⊗ₜ[k] (M.toFibre h).gradeMap g n ((M x).degree n a))
      exact congrArg (fun z => (L.map g).hom m ⊗ₜ[k] z) (M.gradeMap_degree h g n a).symm)

theorem intrinsic_natural {L L' : System k B} (f : L ⟶ L') (n : ℕ) :
    Coefficients.change f (h.row n) ≫ (M.intrinsic h L' n).hom =
      (M.intrinsic h L n).hom ≫ (M.toFibre h).rowMap f n := by
  ext x m a
  rfl

end Bundle
end Monodromy.Singular.Fib
