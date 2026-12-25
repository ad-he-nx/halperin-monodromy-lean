module

public import ArbitraryMonodromy.DescendTwoRows
public import ArbitraryMonodromy.SerreTheorems
public import ArbitraryMonodromy.DescendSphereModel

@[expose] public section

/-! A rank-one description of the two E₂ rows in an oriented
circle fibration. Coefficient isomorphisms respect multiplication by
the degree-zero row. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems CategoryTheory CategoryTheory.Limits TensorProduct
universe u v
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}

abbrev scalars (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  constant X (ModuleCat.of k k)

structure Gysin (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (π : C(Y,X)) where
  F : Fibre k (fun _ : FundamentalGroupoid X => A)
  gr : F.Graded
  I : Comparison π F
  product : ProductComparison π F I gr
  basis : ∀ q : ℤ, q = 0 ∨ q = 1 → ∀ x, k ≃ₗ[k] F.grade x q
  unit : ∀ x, (basis 0 (.inl rfl) x 1).val = (1 : A)
  fixed : ∀ (q : ℤ) (hq : q = 0 ∨ q = 1) {x y} (f : x ⟶ y) (a : k),
    F.gradeMap f q (basis q hq x a) = basis q hq y a
  zero : ∀ q : ℤ, q ≠ 0 → q ≠ 1 → ∀ x, F.grade x q = ⊥

namespace Gysin
variable (G : Gysin k A π) {q : ℤ} (hq : q = 0 ∨ q = 1)

def rowIso (hq : q = 0 ∨ q = 1) : scalars k X ≅ G.F.row (scalars k X) q :=
  NatIso.ofComponents (fun x =>
    ((G.basis q hq x).trans (TensorProduct.lid k _).symm).toModuleIso) (by
      intro x y g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change 1 ⊗ₜ[k] G.basis q hq y a =
        TensorProduct.map (LinearMap.id : k →ₗ[k] k) (G.F.gradeMap g q)
          (1 ⊗ₜ[k] G.basis q hq x a)
      rw [TensorProduct.map_tmul,G.fixed]
      rfl)

lemma square : Square (scalarPair k X)
    (Fibre.pair G.gr (scalarPair k X) (zero_add q))
    (G.rowIso (q := 0) (.inl rfl)).hom (G.rowIso hq).hom (G.rowIso hq).hom := by
  intro x a b
  change k at a b
  change (1:k) ⊗ₜ[k] (G.basis q hq x (a*b)) =
    (1*1:k) ⊗ₜ[k] (Fibre.product G.gr x (zero_add q)
      (G.basis 0 (.inl rfl) x a) (G.basis q hq x b))
  rw [one_mul]
  congr 1
  apply Subtype.ext
  change (G.basis q hq x (a*b)).val =
    (G.basis 0 (.inl rfl) x a).val * (G.basis q hq x b).val
  have ha := map_smul (G.basis 0 (.inl rfl) x) a (1:k)
  rw [smul_eq_mul,mul_one] at ha
  rw [ha,Submodule.coe_smul_of_tower,G.unit,smul_mul_assoc,one_mul,
    ← smul_eq_mul,map_smul,Submodule.coe_smul_of_tower]

abbrev T (k : Type u) [Field k] (π : C(Y,X)) := complex k π (scalars k X)

include G in
lemma zero_row (p q : ℤ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    IsZero (Pages.term (sequence k π).obj 0 (scalars k X) p q) := by
  let R := G.F.row (scalars k X) q
  have hz : 𝟙 R = 0 := by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change z = 0
    change k ⊗[k] G.F.grade x q at z
    induction z using TensorProduct.inductionOn with
    | add z t hz ht => rw [hz,ht,zero_add]
    | tmul z t =>
      have ht : t = 0 := Subtype.ext
        (show t.val ∈ (⊥ : Submodule k A) from (G.zero q h0 h1 x) ▸ t.property)
      rw [ht,TensorProduct.tmul_zero]
  have := (cohomology k X).additive p
  apply (G.I.iso (scalars k X) p q).isZero_iff.mpr
  rw [IsZero.iff_id_eq_zero,← ((cohomology k X).H p).map_id R,hz,CategoryTheory.Functor.map_zero]

include G in
theorem rows : (T k π).TwoRows :=
  fun p q h0 h1 => ModuleCat.isZero_iff_subsingleton.mp (G.zero_row p q h0 h1)

end Gysin
end Monodromy.Singular.Fib
