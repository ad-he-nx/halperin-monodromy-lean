module

public import ArbitraryMonodromy.LocalCup

@[expose] public section

/-! The local system M ⊗ Aⁱ on the base, and its comparison with the
representation at the basepoint via path transport. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) {x y z : FundamentalGroupoid X}

namespace Fibre

def gradeMap (f : x ⟶ y) (i : ℤ) : F.grade x i →ₗ[k] F.grade y i :=
  ((F.map f).toLinearMap.comp (F.grade x i).subtype).codRestrict _ (fun a => F.stable f i _ a.property)

lemma grade_id (i : ℤ) (a : F.grade x i) : F.gradeMap (𝟙 x) i a = a := by
  apply Subtype.ext
  change F.map (𝟙 x) a.val = a.val
  rw [F.id]; rfl

lemma grade_comp (f : x ⟶ y) (g : y ⟶ z) (i : ℤ) (a : F.grade x i) :
    F.gradeMap (f ≫ g) i a = F.gradeMap g i (F.gradeMap f i a) := by
  apply Subtype.ext
  change F.map (f ≫ g) a.val = F.map g (F.map f a.val)
  rw [F.comp]; rfl

abbrev row (L : System k X) (i : ℤ) : System k X where
  obj x := ModuleCat.of k (L.obj x ⊗[k] F.grade x i)
  map f := ModuleCat.ofHom (TensorProduct.map (L.map f).hom (F.gradeMap f i))
  map_id x := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change TensorProduct.map _ _ _ = _
    rw [map_tmul,L.map_id,F.grade_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change TensorProduct.map (L.map (f ≫ g)).hom (F.gradeMap (f ≫ g) i) (m ⊗ₜ[k] a) =
      TensorProduct.map (L.map g).hom (F.gradeMap g i)
        (TensorProduct.map (L.map f).hom (F.gradeMap f i) (m ⊗ₜ[k] a))
    rw [map_tmul,map_tmul,map_tmul,F.grade_comp,L.map_comp]
    rfl

def rowMap (f : L ⟶ M) (i : ℤ) : F.row L i ⟶ F.row M i where
  app x := ModuleCat.ofHom (TensorProduct.map (f.app x).hom (LinearMap.id : F.grade x i →ₗ[k] _))
  naturality x y g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality g)) m
    exact congrArg (fun z => z ⊗ₜ[k] F.gradeMap g i a) e

variable [PathConnectedSpace X] {U W : Rep.{u} k (FundamentalGroup X b)}

def pointIso (U : Rep.{u} k (FundamentalGroup X b)) (i : ℤ) (x : FundamentalGroupoid X) :
    (F.row (system b U) i).obj x ≅ (system b (Serre.row (F.action b) U i)).obj x where
  hom := ModuleCat.ofHom (TensorProduct.map (LinearMap.id : U →ₗ[k] U)
    (F.gradeMap (path b x).inv i))
  inv := ModuleCat.ofHom (TensorProduct.map (LinearMap.id : U →ₗ[k] U)
    (F.gradeMap (path b x).hom i))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change m ⊗ₜ[k] F.gradeMap (path b x).hom i (F.gradeMap (path b x).inv i a) = m ⊗ₜ[k] a
    rw [← grade_comp,Iso.inv_hom_id,grade_id]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change m ⊗ₜ[k] F.gradeMap (path b x).inv i (F.gradeMap (path b x).hom i a) = m ⊗ₜ[k] a
    rw [← grade_comp,Iso.hom_inv_id,grade_id]

def rowIso (U : Rep.{u} k (FundamentalGroup X b)) (i : ℤ) :
    F.row (system b U) i ≅ system b (Serre.row (F.action b) U i) :=
  NatIso.ofComponents (F.pointIso b U i) (by
    intro x y g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    change U.ρ (loop b g) m ⊗ₜ[k] F.gradeMap (path b y).inv i (F.gradeMap g i a) =
      U.ρ (loop b g) m ⊗ₜ[k] F.gradeMap (loop b g).asHom i (F.gradeMap (path b x).inv i a)
    rw [← grade_comp,← grade_comp]
    simp [loop])

lemma rowIso_natural (f : U ⟶ W) (i : ℤ) :
    F.rowMap (change b f) i ≫ (F.rowIso b W i).hom =
      (F.rowIso b U i).hom ≫ change b (Serre.rowChange (F.action b) f i) := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m a
  rfl

end Fibre
end Monodromy.LocalSystems
