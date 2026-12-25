module

public import ArbitraryMonodromy.GaloisAction

@[expose] public section

/-!
Rational representations of the group of geometric points with matrix
coefficients defined over k. The Galois stability required by descent
follows from the definition and the multiplication table.
-/

noncomputable section
namespace Monodromy.Descent
open Module CategoryTheory Transfer
universe u v w z b
variable {k : Type v} [Field k] {K : Type u} [Field K] [Algebra k K]
    {A : Type w} [CommRing A] [Algebra K A] {V : ℤ → Submodule K A}
    {β : Type b} [Fintype β] {δ : β → ℤ} {B : Basis β K A}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Algebra of functions generated over k by the entries of the
automorphism matrix and the entries of its inverse in the given basis. -/
def coordinates (k : Type*) [Field k] [Algebra k K] (B : Basis β K A)
    (V : ℤ → Submodule K A) : Subalgebra k (group V → K) :=
  Algebra.adjoin k {f | ∃ i j,
    f = (fun g => B.equivFun ((action V).rep g (B j)) i) ∨
    f = (fun g => B.equivFun ((action V).rep g⁻¹ (B j)) i)}

lemma coordinates_mem {f : group V → K} (hf : f ∈ coordinates k B V) :
    f ∈ (action V).functions := by
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,j,h⟩ := h
    exact Algebra.subset_adjoin ⟨B j,B.coord i,h⟩
  | algebraMap a => exact (action V).functions.algebraMap_mem (algebraMap k K a)
  | add _ _ _ _ hx hy => exact (action V).functions.add_mem hx hy
  | mul _ _ _ _ hx hy => exact (action V).functions.mul_mem hx hy

lemma coordinates_conjugate (H : TableOver k B) (ad : Adapted B δ V)
    (σ : K ≃ₐ[k] K) (g : group V) {f : group V → K} (hf : f ∈ coordinates k B V) :
    σ (f (conjugatePoint σ g H ad)) = f g := by
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,j,rfl|rfl⟩ := h
    · exact coord_conjugate σ H ad g i j
    · exact coord_conjugate σ H ad g⁻¹ i j
  | algebraMap a => exact σ.commutes a
  | add _ _ _ _ hx hy => rw [Pi.add_apply,Pi.add_apply,map_add,hx,hy]
  | mul _ _ _ _ hx hy => rw [Pi.mul_apply,Pi.mul_apply,map_mul,hx,hy]

def DefinedOver (k : Type*) [Field k] [Algebra k K] (B : Basis β K A)
    {X : Rep.{z} K (group V)} (a : Basis ι K X) : Prop :=
  ∀ i j, (fun g => matrices X a g i j) ∈ coordinates k B V

variable {X Y : Rep.{z} K (group V)} {a : Basis ι K X} {b : Basis κ K Y}

lemma DefinedOver.rational (h : DefinedOver k B (X := X) a) : RationalFor (action V) X := by
  apply RationalFor.of_forward
  intro x l
  let f := fun j i g => a.repr x j * (matrices X a g i j * l (a i))
  have eq : (fun g => l (X.ρ g x)) = ∑ j, ∑ i, f j i := by
    funext g
    conv => lhs; rw [← a.sum_repr x,map_sum,map_sum]
    simp only [Finset.sum_apply,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    conv => lhs; rw [← a.sum_repr (X.ρ g (a j)),map_sum]
    simp only [map_smul,smul_eq_mul,Finset.mul_sum,f,matrices,LinearMap.toMatrix_apply]
  rw [eq]
  let R := (action V).functions
  exact R.sum_mem fun j _ => R.sum_mem fun i _ =>
    R.mul_mem (R.algebraMap_mem (a.repr x j))
      (R.mul_mem (coordinates_mem (h i j)) (R.algebraMap_mem (l (a i))))

lemma DefinedOver.stable (H : TableOver k B) (ad : Adapted B δ V)
    (hx : DefinedOver k B (X := X) a) (hy : DefinedOver k B (X := Y) b) :
    StablePair k (matrices X a) (matrices Y b) := by
  intro σ g
  exact ⟨conjugatePoint σ g H ad,
    Matrix.ext fun i j => coordinates_conjugate H ad σ g (hx i j),
    Matrix.ext fun i j => coordinates_conjugate H ad σ g (hy i j)⟩

end Monodromy.Descent

namespace Monodromy
open Module CategoryTheory Descent Transfer
universe u v w z b
variable {k : Type v} [Field k] {K : Type u} [Field K] [Algebra k K] [IsGalois k K] [CharZero K]
    {A : Type w} [CommRing A] [Algebra K A] {V : ℤ → Submodule K A}
    {β : Type b} [Fintype β] {δ : β → ℤ} {B : Basis β K A}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Corollary 3, second assertion in rational bases. In particular take
k = ℚ and K an algebraic closure. The conclusion commutes with every
graded automorphism over K, including those outside the k-points. -/
theorem WeightedCI.rational_form (H : WeightedCI V) (ad : Adapted B δ V) (table : TableOver k B)
    {X Y : Rep.{z} K (group V)}
    (a : Basis ι K X) (b : Basis κ K Y)
    (hx : DefinedOver k B (X := X) a) (hy : DefinedOver k B (X := Y) b)
    (f : X ⟶ Y) (inj : Function.Injective f.hom) (F : Matrix κ ι k)
    (entries : LinearMap.toMatrix a b f.hom.toLinearMap = F.map (algebraMap k K)) :
    ∃ R : Matrix ι κ k, Retracts (matrices X a) (matrices Y b)
      (F.map (algebraMap k K)) (R.map (algebraMap k K)) := by
  have := Module.Finite.of_basis a
  have := Module.Finite.of_basis b
  exact H.split_over hx.rational hy.rational a b (DefinedOver.stable table ad hx hy) f inj F entries

end Monodromy
