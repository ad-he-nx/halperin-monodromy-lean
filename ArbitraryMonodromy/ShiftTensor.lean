module

public import ArbitraryMonodromy.UniversalMaps

@[expose] public section

/-! A degree projection on the input of the universal class is a change
of coefficients. Projection on its output is projection on a fibre row.
The two commute, and agree when applied to the identity. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} (p : Projectors P) (s i : ℤ)

def out (M : Rep.{u} k G) (i : ℤ) := output P M (p.proj i) (p.equiv i)

def projDual : dual P ⟶ dual P :=
  arrow (Dual.transpose (p.proj i)) (by
    intro g f
    apply LinearMap.ext
    intro x
    change f (P.rep g⁻¹ (p.proj i x)) = f (p.proj i (P.rep g⁻¹ x))
    rw [p.equiv])

def input := change P (projDual p i)

lemma out_pure (M : Rep.{u} k G) (m : M) (x : A) :
    (out p M i).hom (m ⊗ₜ[k] x) = m ⊗ₜ[k] p.proj i x := rfl

lemma out_empty (M : Rep.{u} k G) (h : P.grade i = ⊥) : out p M i = 0 := by
  apply arrow_ext
  intro x
  change M ⊗[k] A at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m x =>
    have he := p.mem i x
    rw [h, Submodule.mem_bot] at he
    rw [out_pure, he, tmul_zero]
    rfl

lemma out_insert (M : Rep.{u} k G) (unit : (1 : A) ∈ P.grade 0) :
    insert P M ≫ out p M 0 = insert P M := by
  apply arrow_ext
  intro x
  change x ⊗ₜ[k] p.proj 0 1 = x ⊗ₜ[k] (1 : A)
  rw [p.on_grade 0 0 1 unit, ite_eq_left rfl]

variable [FiniteDimensional k A]

lemma input_eval (z : Dual k A ⊗[k] A) (a : A) :
    eval₁ ((input p i).hom z) a = eval₁ z (p.proj i a) := by
  induction z using TensorProduct.inductionOn with
  | add z y hz hy => simp only [map_add, LinearMap.add_apply, hz, hy]
  | tmul f x =>
    change eval₁ ((Dual.transpose (p.proj i) f) ⊗ₜ[k] x) a = _
    rw [eval₁, dualTensorHomEquiv_tmul, dualTensorHomEquiv_tmul]
    rfl

lemma output_eval (z : Dual k A ⊗[k] A) (a : A) :
    eval₁ ((out p (dual P) i).hom z) a = p.proj i (eval₁ z a) := by
  induction z using TensorProduct.inductionOn with
  | add z y hz hy => simp only [map_add, LinearMap.add_apply, hz, hy]
  | tmul f x =>
    rw [out_pure, eval₁, dualTensorHomEquiv_tmul, dualTensorHomEquiv_tmul, map_smul]

lemma proj_identity :
    Fixed.map (input p i) (identity P) = Fixed.map (out p (dual P) i) (identity P) := by
  apply Subtype.ext
  apply (eval₁ (k := k) (A := A)).injective
  ext a
  change eval₁ ((input p i).hom (identity P).val) a = eval₁ ((out p (dual P) i).hom (identity P).val) a
  rw [input_eval, output_eval, identity_eval, identity_eval]

lemma hom_sum_apply {M N : Rep.{u} k G} (t : Finset ℤ) (f : ℤ → (M ⟶ N)) (x : M) :
    (∑ j ∈ t, f j).hom x = ∑ j ∈ t, (f j).hom x := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl

lemma sum_inputs : ∑ i ∈ p.degrees, input p i = 𝟙 (unary P) := by
  apply arrow_ext
  intro z
  apply (eval₁ (k := k) (A := A)).injective
  ext a
  rw [hom_sum_apply, map_sum, LinearMap.sum_apply]
  change ∑ j ∈ p.degrees, eval₁ ((input p j).hom z) a = eval₁ z a
  calc
    _ = ∑ j ∈ p.degrees, eval₁ z (p.proj j a) :=
      Finset.sum_congr rfl fun j _ => input_eval p j z a
    _ = _ := by rw [← map_sum, p.sum]

/-- Retain just the block from Aⁱ to A^(i−s) in an endomorphism. -/
def block : unary P ⟶ (P.data s).E :=
  let L : Dual k A ⊗[k] A →ₗ[k] End k A :=
    { toFun := fun z => ((p.proj (i-s)).comp (eval₁ z)).comp (p.proj i)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let B := L.codRestrict (P.shifts s) (by
    intro z d x hx
    change p.proj (i-s) (eval₁ z (p.proj i x)) ∈ _
    rw [p.on_grade i d _ hx]
    split
    · subst d; exact p.mem _ _
    · rw [map_zero,map_zero]; exact Submodule.zero_mem _)
  arrow B (by
    intro g z
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change p.proj (i-s) (eval₁ ((P.rep.dual.tprod P.rep) g z) (p.proj i a)) =
      P.rep g (p.proj (i-s) (eval₁ z (p.proj i (P.rep g⁻¹ a))))
    rw [eval₁_action, p.equiv, p.equiv i])

lemma block_eq :
    block p s i ≫ includeEnd P s = input p i ≫ out p (dual P) (i-s) := by
  apply arrow_ext
  intro z
  apply (eval₁ (k := k) (A := A)).injective
  ext a
  change eval₁ (eval₁.symm ((block p s i).hom z).val) a =
    eval₁ ((out p (dual P) (i-s)).hom ((input p i).hom z)) a
  rw [output_eval, input_eval, LinearEquiv.apply_symm_apply]
  rfl

theorem assemble (H : Rep.{u} k G ⥤ ModuleCat.{w} k) [H.Additive] (z : H.obj (unary P))
    (h : ∀ i, (H.map (out p (dual P) (i-s))).hom ((H.map (input p i)).hom z) =
      (H.map (input p i)).hom z) :
    ∃ x, (H.map (includeEnd P s)).hom x = z := by
  refine ⟨∑ i ∈ p.degrees, (H.map (block p s i)).hom z, ?_⟩
  have he (i) : (H.map (includeEnd P s)).hom ((H.map (block p s i)).hom z) =
      (H.map (input p i)).hom z := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← H.map_comp, block_eq, H.map_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, h]
  rw [map_sum]
  simp only [he]
  rw [← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← H.map_sum, sum_inputs, H.map_id]
  rfl

end Monodromy.Coefficients
