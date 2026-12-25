module

public import ArbitraryMonodromy.FilteredColumn
public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! On each fibre the pulled-back local system is canonically
isomorphic to the constant system with value its stalk. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}


lemma base_eq (x : X) :
    FundamentalGroupoid.map (inc π x) ⋙ FundamentalGroupoid.map π =
    (Functor.const _).obj (FundamentalGroupoid.mk x) := by
  rw [← FundamentalGroupoid.map_comp,show π.comp (inc π x) = ContinuousMap.const _ x from
    ContinuousMap.ext fun y => y.property]
  refine CategoryTheory.Functor.ext (fun _ => ?_) ?_
  · rfl
  rintro a b ⟨p⟩
  change 𝟙 (FundamentalGroupoid.mk x) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

def trivialOver (x : X) (F : FundamentalGroupoid Y ⥤ FundamentalGroupoid X)
    (e : F = (Functor.const _).obj (FundamentalGroupoid.mk x)) (L : System k X) :
    F ⋙ L ≅ constant Y (L.obj ⟨x⟩) := by
  rw [e]
  exact NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    change L.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [L.map_id])

lemma trivialOver_app (x : X) (F : FundamentalGroupoid Y ⥤ FundamentalGroupoid X)
    (e : F = (Functor.const _).obj (FundamentalGroupoid.mk x)) (L : System k X)
    (y : FundamentalGroupoid Y) :
    (trivialOver x F e L).hom.app y = L.map (eqToHom (show F.obj y = ⟨x⟩ by rw [e]; rfl)) := by
  subst F
  exact (L.map_id _).symm

def trivial (L : System k X) (x : X) :
    coeff π L x ≅ constant (fiber π x) (L.obj ⟨x⟩) :=
  trivialOver x _ (base_eq π x) L

lemma trivial_app (L : System k X) (x : X) (y : FundamentalGroupoid (fiber π x)) :
    (trivial π L x).hom.app y = L.map (eqToHom
      (show FundamentalGroupoid.mk (π y.as.val) = ⟨x⟩ from congrArg _ y.as.property)) :=
  trivialOver_app x _ (base_eq π x) L y

def trivialH (L : System k X) (n : ℕ) (x : X) :
    (D k (fiber π x)).Group n (coeff π L x) ≃ₗ[k] Ordinary (L.obj ⟨x⟩) (fiber π x) n :=
  (((D k (fiber π x)).natH n).mapIso (trivial π L x)).toLinearEquiv

end Monodromy.Singular.Vertical
