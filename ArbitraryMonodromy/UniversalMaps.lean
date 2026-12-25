module

public import ArbitraryMonodromy.Horizontal
public import ArbitraryMonodromy.Projectors

@[expose] public section

/-! Identification of the three tensor operations on columns with the
three representation maps defining the Leibniz defect. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    (P : GradedAction k G A) [FiniteDimensional k A] (s : ℤ)

def includeEnd : (P.data s).E ⟶ unary P :=
  arrow (eval₁.symm.toLinearMap.comp (P.shifts s).subtype) (by
    intro g x
    change P.shifts s at x
    apply (eval₁ (k := k) (A := A)).injective
    ext a
    change eval₁ (eval₁.symm ((P.ends s g x).val)) a =
      eval₁ ((P.rep.dual.tprod P.rep) g (eval₁.symm x.val)) a
    rw [eval₁_action, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl)

def toBilinear : binary P ⟶ (P.data s).B :=
  arrow eval₂ (by
    intro g x
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact eval₂_action P g x a b)

theorem post_eq : includeEnd P s ≫ change P (multiply P) ≫ toBilinear P s = (P.data s).post := by
  apply arrow_ext
  intro x
  change P.shifts s at x
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change eval₂ ((change P (multiply P)).hom (eval₁.symm x.val)) a b = x.val (a*b)
  rw [after, LinearEquiv.apply_symm_apply]

theorem left_eq :
    includeEnd P s ≫ (pairing P).right P (identity P) ≫ toBilinear P s = (P.data s).left := by
  apply arrow_ext
  intro x
  change P.shifts s at x
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change eval₂ ((pairing P).times (eval₁.symm x.val) (identity P).val) a b = x.val a * b
  rw [product, LinearEquiv.apply_symm_apply, identity_eval]

theorem right_eq :
    includeEnd P s ≫ (pairing P).left P (identity P) ≫ toBilinear P s = (P.data s).right := by
  apply arrow_ext
  intro x
  change P.shifts s at x
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change eval₂ ((pairing P).times (identity P).val (eval₁.symm x.val)) a b = a * x.val b
  rw [product, LinearEquiv.apply_symm_apply, identity_eval]

theorem detect
    (H : Rep.{u} k G ⥤ ModuleCat.{w} k) [H.Additive]
    (sp : IsSplitMono (P.data s).defect) (z : H.obj (unary P))
    (hz : ∃ x, (H.map (includeEnd P s)).hom x = z)
    (rule : (H.map (change P (multiply P))).hom z =
      (H.map ((pairing P).right P (identity P))).hom z +
      (H.map ((pairing P).left P (identity P))).hom z) : z = 0 := by
  obtain ⟨x,rfl⟩ := hz
  have zero : x = 0 := by
    apply (P.data s).detect H sp
    rw [← post_eq, ← left_eq, ← right_eq]
    simp only [H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, rule, map_add]
  rw [zero, map_zero]

end Monodromy.Coefficients
