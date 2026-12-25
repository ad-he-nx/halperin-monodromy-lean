module

public import ArbitraryMonodromy.FiniteImage
public import ArbitraryMonodromy.Gradings

@[expose] public section

/-!
A left inverse simultaneously equivariant for every graded algebra
automorphism over the field. The finite-field result is used here with
the whole automorphism group so each subsequent comparison may involve
a different group element.
-/

noncomputable section
namespace Monodromy.Transfer
open Module CategoryTheory MvPolynomial
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {s : ℤ} {G : Type*} [Group G]
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

def defect (f : End₀) : Bil₀ :=
  (LinearMap.mul k A).compr₂ f - (LinearMap.mul k A).comp f - (LinearMap.mul k A).compl₂ f

def conjugate (g h : End₀) (a : Bil₀) : Bil₀ := (a.compl₁₂ h h).compr₂ g

lemma defect_apply (f : End₀) (x y : A) :
    defect f x y = f (x*y) - f x * y - x * f y := rfl

lemma conjugate_apply (g h : End₀) (a : Bil₀) (x y : A) :
    conjugate g h a x y = g (a (h x) (h y)) := rfl

structure Preserves (V : ℤ → Submodule k A) (g : End₀) : Prop where
  mul : ∀ x y, g (x * y) = g x * g y
  shift : Shift V 0 g

structure InversePair (V : ℤ → Submodule k A) (g h : End₀) : Prop where
  direct : Preserves V g
  reverse : Preserves V h
  left : g.comp h = LinearMap.id
  right : h.comp g = LinearMap.id

structure Splitting (V : ℤ → Submodule k A) (s : ℤ) where
  proj : (A →ₗ[k] A →ₗ[k] A) →ₗ[k] (A →ₗ[k] A)
  shift : ∀ a, Shift V s (proj a)
  inverse : ∀ f, Shift V s f → proj (defect f) = f
  equiv : ∀ g h, InversePair V g h → ∀ a x, proj (conjugate g h a) x = g (proj a (h x))

lemma Preserves.comp {g h : End₀} (hg : Preserves V g) (hh : Preserves V h) :
    Preserves V (g.comp h) where
  mul := fun x y => by simp only [LinearMap.comp_apply, hh.mul, hg.mul]
  shift := fun d x hx => hg.shift d _ (by simpa using hh.shift d x hx)

def group (V : ℤ → Submodule k A) : Subgroup (A ≃ₗ[k] A) where
  carrier := {g | Preserves V g.toLinearMap ∧ Preserves V g.symm.toLinearMap}
  one_mem' := by
    have H : Preserves V (LinearMap.id : End₀) :=
      ⟨fun _ _ => rfl, fun d x hx => by rw [sub_zero]; exact hx⟩
    exact ⟨H, H⟩
  mul_mem' := fun {g h} hg hh => ⟨hg.1.comp hh.1, hh.2.comp hg.2⟩
  inv_mem' := fun {_} h => ⟨h.2, h.1⟩

def action (V : ℤ → Submodule k A) : GradedAction k (group V) A where
  rep := {
    toFun g := g.val.toLinearMap
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  grade := V
  mul := fun g => g.property.1.mul
  stable := fun g d x hx => by
    have H := g.property.1.shift d x hx
    rw [sub_zero] at H
    exact H

theorem of_split (sp : IsSplitMono ((action V).data s).defect) :
    Nonempty (Splitting V s) := by
  let D := (action V).data s
  let r := retraction D.defect
  let ρ : (A →ₗ[k] A →ₗ[k] A) →ₗ[k] (action V).shifts s := r.hom.toLinearMap
  refine ⟨⟨((action V).shifts s).subtype.comp ρ, fun a => (ρ a).property, ?_, ?_⟩⟩
  · intro f hf
    let x : D.E := (⟨f, hf⟩ : (action V).shifts s)
    have he := congrArg (fun u : D.E ⟶ D.E => u.hom x) (IsSplitMono.id D.defect)
    exact congrArg (fun a : (action V).shifts s => a.val) he
  · intro g h pair a x
    let u : group V := ⟨LinearEquiv.ofLinearMap g h pair.left pair.right, pair.direct, pair.reverse⟩
    have he := Rep.hom_comm_apply r u (show D.B from a)
    exact congrArg (fun f : (action V).shifts s => f.val x) he

theorem Splitting.split (P : GradedAction k G A) (R : Splitting P.grade s) :
    IsSplitMono (P.data s).defect := by
  let π := R.proj.codRestrict (P.shifts s) R.shift
  apply split_of_linear _ π
  · intro f
    change P.shifts s at f
    exact Subtype.ext (R.inverse f.val f.property)
  · intro g a
    change A →ₗ[k] A →ₗ[k] A at a
    have hg (u : G) : Preserves P.grade (P.rep u) :=
      ⟨P.mul u, fun d x hx => by rw [sub_zero]; exact P.stable u d x hx⟩
    have pair : InversePair P.grade (P.rep g) (P.rep g⁻¹) :=
      ⟨hg g, hg _, LinearMap.ext (P.rep.self_inv_apply g), LinearMap.ext (P.rep.inv_self_apply g)⟩
    apply Subtype.ext
    apply LinearMap.ext
    exact R.equiv _ _ pair a

section FiniteField
variable {ι : Type*} [Fintype ι]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

theorem finite_splitting [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    [FiniteDimensional k (S ⧸ I)] (dim : finrank k (S ⧸ I) < p)
    (P : Presentation w I F) (square : F.length = Fintype.card ι)
    (rows : BranchInput w I F.length p) (hs : 0 < s) : Nonempty (Splitting (piece w I) s) := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr P.proper
  let M := action (piece w I)
  have := M.finite_image
  have hc : (Nat.card (group (piece w I) ⧸ M.kernel) : k) ≠ 0 := by
    apply M.image_order p dim (P.dimension_duality square)
    intro D nil hD
    exact P.nilpotent p hp.out.one_lt rows nil hD
  apply of_split
  apply M.split_image s hc
  apply M.defect_injective
  intro D hD
  exact P.negative p hp.out.one_lt (rows _ rfl P) hs hD

end FiniteField
end Monodromy.Transfer
