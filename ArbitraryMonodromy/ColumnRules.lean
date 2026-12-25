module

public import ArbitraryMonodromy.ShiftTensor

@[expose] public section

/-!
The coefficient proof using ordinary naturality, bidegree and a cup
product with classes in base degree zero. We work with the full fibre
algebra in each column. The sign of the second Leibniz term is absorbed
in cupD. It is positive in base degree zero for an evenly graded fibre.
-/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P} {r : ℤ}

abbrev Cohomology (k : Type u) (G : Type v) [Field k] [Group G] :=
  ℤ → (Rep.{u} k G ⥤ ModuleCat.{w} k)

abbrev Col (P : GradedAction k G A) (H : Cohomology.{u,v,w} k G)
    (a : ℤ) (M : Rep.{u} k G) := (H a).obj (total P M)

/-- Formal properties of a differential on columns Hᵃ(B, M ⊗ A).
No special coefficient systems, defect, injectivity, or recovery formula
occur among these hypotheses. -/
structure Rules (p : Projectors P) (r : ℤ) where
  H : Cohomology.{u,v,w} k G
  additive : ∀ a, (H a).Additive
  cl : ∀ {M : Rep.{u} k G}, Fixed M → (H 0).obj M
  cl_map : ∀ {M N} (f : M ⟶ N) x, cl (Fixed.map f x) = ((H 0).map f).hom (cl x)
  d : ∀ (a : ℤ) (M : Rep.{u} k G), Col P H a M →ₗ[k] Col P H (a+r) M
  natural : ∀ a {M N} (f : M ⟶ N) x,
    d a N (((H a).map (change P f)).hom x) = ((H (a+r)).map (change P f)).hom (d a M x)
  bidegree : ∀ a M i x, d a M (((H a).map (out p M i)).hom x) =
    ((H (a+r)).map (out p M (i-(r-1)))).hom (d a M x)
  cupD : ∀ a {M N R} (_ : Pair M N R),
    Col P H a M →ₗ[k] Col P H (0+r) N →ₗ[k] Col P H (a+r) R
  cupD_zero : ∀ {M N R} (B : Pair M N R) (u : Fixed (total P M)) y,
    cupD 0 B (cl u) y = ((H (0+r)).map (B.left P u)).hom y
  leibniz : ∀ a {M N R} (B : Pair M N R) x (v : Fixed (total P N)),
    d a R (((H a).map (B.right P v)).hom x) =
      ((H (a+r)).map (B.right P v)).hom (d a M x) + cupD a B x (d 0 N (cl v))

namespace Rules
variable (L : Rules.{u,v,w} p r) [FiniteDimensional k A]

def universal := L.d 0 (dual P) (L.cl (identity P))

lemma shifted : ∃ x, ((L.H (0+r)).map (includeEnd P (r-1))).hom x = L.universal := by
  have := L.additive (0+r)
  apply assemble p
  intro i
  have e : ((L.H (0+r)).map (input p i)).hom L.universal =
      ((L.H (0+r)).map (out p (dual P) (i-(r-1)))).hom L.universal := by
    unfold universal
    rw [input, ← L.natural, ← L.cl_map, ← input, proj_identity, L.cl_map, L.bidegree]
  have idem : out p (dual P) (i-(r-1)) ≫ out p (dual P) (i-(r-1)) =
      out p (dual P) (i-(r-1)) := by
    apply arrow_ext
    intro z
    apply (eval₁ (k := k) (A := A)).injective
    ext x
    change eval₁ ((out p (dual P) _).hom ((out p (dual P) _).hom z)) x = _
    rw [output_eval, output_eval, p.on_grade _ _ _ (p.mem _ _), ite_eq_left rfl]
  rw [e, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, idem]

lemma defect :
    ((L.H (0+r)).map (change P (multiply P))).hom L.universal =
      ((L.H (0+r)).map ((pairing P).right P (identity P))).hom L.universal +
      ((L.H (0+r)).map ((pairing P).left P (identity P))).hom L.universal := by
  unfold universal
  rw [← L.natural, ← L.cl_map, identity_product, L.cl_map, L.leibniz, L.cupD_zero]

theorem universal_zero (split : IsSplitMono (P.data (r-1)).defect) : L.universal = 0 := by
  have := L.additive (0+r)
  exact detect P (r-1) _ split L.universal L.shifted L.defect

omit [FiniteDimensional k A] in
lemma horizontal (H : WeightedCI P.grade) (hr : 2 ≤ r) (a : ℤ)
    (M : Rep.{u} k G) (x : (L.H a).obj M) :
    L.d a M (((L.H a).map (insert P M)).hom x) = 0 := by
  have := L.additive (a+r)
  have he := L.bidegree a M 0 (((L.H a).map (insert P M)).hom x)
  have fix : ((L.H a).map (out p M 0)).hom (((L.H a).map (insert P M)).hom x) =
      ((L.H a).map (insert P M)).hom x := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, out_insert p M H.unit]
  rw [fix, out_empty p _ M (H.below_zero _ (by omega)), (L.H (a+r)).map_zero] at he
  exact he

theorem zero (H : WeightedCI P.grade) (hr : 2 ≤ r) (split : IsSplitMono (P.data (r-1)).defect)
    (a : ℤ) (M : Rep.{u} k G) (x : Col P L.H a M) : L.d a M x = 0 := by
  let y := ((L.H a).map (insert P (total P M))).hom x
  have he : ((L.H a).map ((evaluation P M).right P (identity P))).hom y = x := by
    unfold y
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, recover, (L.H a).map_id]
    rfl
  have hy : L.d a (total P M) y = 0 := L.horizontal H hr a _ x
  have hu : L.d 0 (dual P) (L.cl (identity P)) = 0 := L.universal_zero split
  rw [← he, L.leibniz, hy, hu, map_zero, map_zero, add_zero]

end Rules
end Monodromy.Coefficients
