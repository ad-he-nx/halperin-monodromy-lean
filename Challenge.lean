module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Halperin’s conjecture for fibrations with arbitrary monodromy -/

@[expose] public noncomputable section

namespace Halperin
open Convexity Module CategoryTheory
open scoped Topology DirectSum TensorProduct
variable {k X B E : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]

open scoped unitInterval in
/-- The homotopy lifting property for all finite cubes, including a point. -/
def Serre (π : C(E, B)) : Prop :=
  ∀ (n : ℕ) (f : C((Fin n → I), E)) (g : C(I × (Fin n → I), B)),
    (∀ a, π (f a) = g (0, a)) →
    ∃ F : C(I × (Fin n → I), E), (∀ a, F (0, a) = f a) ∧ ∀ t a, π (F (t, a)) = g (t, a)

abbrev fibre (π : C(E, B)) (b : B) := {e : E // π e = b}
def inclusion (π : C(E, B)) (b : B) : C(fibre π b, E) := ⟨Subtype.val, continuous_subtypeVal⟩

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := C(Delta n, X)
def vertex (n : ℕ) : Delta n := StdSimplex.single 0

/-- The affine map induced by an order-preserving map of vertices. -/
def affine {m n : ℕ} (f : Fin (m+1) →o Fin (n+1)) : C(Delta m, Delta n) :=
  ⟨StdSimplex.map f, StdSimplex.continuous_map _ _⟩

/-- A local system is a functor from the fundamental groupoid to vector spaces. -/
abbrev System (k X : Type) [Field k] [TopologicalSpace X] := FundamentalGroupoid X ⥤ ModuleCat.{0} k

/-- Cochains take values over the first vertex. -/
abbrev Cochains (L : System k X) (n : ℕ) :=
  (σ : Simplex X n) → L.obj ⟨σ (vertex n)⟩

/-- Transport from the first vertex of the face to that of the simplex.
All paths between the two vertices inside the simplex are homotopic. -/
def facePull (L : System k X) {n : ℕ} (f : C(Delta n, Delta (n+1))) :
    Cochains L n →ₗ[k] Cochains L (n+1) where
  toFun x σ := (L.map ((FundamentalGroupoid.map σ).map
    (⟦PathConnectedSpace.somePath (f (vertex n)) (vertex (n+1))⟧ :
      FundamentalGroupoid.mk (f (vertex n)) ⟶ FundamentalGroupoid.mk (vertex (n+1))))).hom
        (x (σ.comp f))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def omitVertex (n i : ℕ) : Fin (n+1) →o Fin (n+2) where
  toFun j := ⟨if j.val < i then j.val else j.val + 1, by
    split
    · exact Nat.lt_succ_of_lt j.isLt
    · exact Nat.succ_lt_succ j.isLt⟩
  monotone' := by
    intro x y h
    change (if x.val < i then x.val else x.val + 1) ≤ (if y.val < i then y.val else y.val + 1)
    split <;> split
    · exact h
    · exact Nat.le_succ_of_le h
    · next hx hy => exact (hx (Nat.lt_of_le_of_lt h hy)).elim
    · exact Nat.succ_le_succ h

/-- Singular coboundary with local coefficients. -/
def d (L : System k X) (n : ℕ) : Cochains L n →ₗ[k] Cochains L (n+1) :=
  ∑ i ∈ Finset.range (n+2), (-1 : k)^i • facePull L (affine (omitVertex n i))

/-- The Serre filtration Fᵖ. A cochain vanishes on each simplex whose
projection to the base factors through a simplex of dimension less than p. -/
def filtered (π : C(E, B)) {M : System k E} {n : ℕ} (p : ℤ) (x : Cochains M n) : Prop :=
  ∀ (σ : Simplex E n) (m : ℕ), (m : ℤ) < p →
    (∃ (τ : Simplex B m) (θ : Fin (n+1) →o Fin (m+1)), π.comp σ = τ.comp (affine θ)) → x σ = 0

/-- Vanishing of all dᵣ for r ≥ 2, stated on representatives. For an
r-cycle x in Fᵖ, the class of dx in column p+r is zero exactly when
dx agrees with dz modulo Fᵖ⁺ʳ⁺¹ for some z in Fᵖ⁺¹. -/
def Collapse (k : Type) [Field k] (π : C(E, B)) : Prop :=
  ∀ (L : System k B) (r : ℤ), 2 ≤ r → ∀ (p : ℤ) (n : ℕ),
    let M := FundamentalGroupoid.map π ⋙ L
    ∀ x : Cochains M n, filtered π p x → filtered π (p+r) (d M n x) →
      ∃ z : Cochains M n, filtered π (p+1) z ∧ filtered π (p+r+1) (d M n x - d M n z)

/-- The constant one-dimensional coefficient system. -/
abbrev scalars (k X : Type) [Field k] [TopologicalSpace X] : System k X := (Functor.const _).obj (ModuleCat.of k k)

/-- Ordinary singular cocycles and coboundaries. -/
abbrev cycles (k X : Type) [Field k] [TopologicalSpace X] (n : ℕ) :=
  LinearMap.ker (d (scalars k X) n)

def boundaries (k X : Type) [Field k] [TopologicalSpace X] :
    ∀ n : ℕ, Submodule k (cycles k X n)
  | 0 => ⊥
  | n+1 => (LinearMap.range (d (scalars k X) n)).comap (cycles k X (n+1)).subtype

/-- Singular cohomology in degree n. -/
abbrev H (k X : Type) [Field k] [TopologicalSpace X] (n : ℕ) :=
  cycles k X n ⧸ boundaries k X n
abbrev betti (X : Type) [TopologicalSpace X] (n : ℕ) := finrank ℚ (H ℚ X n)

/-- For a positively elliptic fibre, collapse holds for all rational local
systems pulled back from a path-connected base, with arbitrary monodromy. -/
theorem arbitrary_monodromy [PathConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ
      (⨁ i : ℕ, ℚ ⊗[ℤ] Additive (π_ (i+2) (fibre π b) y)))
    (cohomology : Module.Finite ℚ (⨁ i : ℕ, H ℚ (fibre π b) i))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (betti (fibre π b) i : ℤ)) :
    Collapse ℚ π := by
  sorry

/-- For a simply connected base each rational cocycle of the fibre
extends to the total space, so restriction in cohomology is surjective. -/
theorem cocycle_extension [SimplyConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ
      (⨁ i : ℕ, ℚ ⊗[ℤ] Additive (π_ (i+2) (fibre π b) y)))
    (cohomology : Module.Finite ℚ (⨁ i : ℕ, H ℚ (fibre π b) i))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (betti (fibre π b) i : ℤ))
    (n : ℕ) (z : cycles ℚ (fibre π b) n) :
    ∃ c : cycles ℚ E n, ∀ τ : Simplex (fibre π b) n, c.val ((inclusion π b).comp τ) = z.val τ := by
  sorry

/-- For a simply connected base with finite Betti numbers in every degree,
the Betti numbers of the total space are given by convolution. -/
theorem betti_formula [SimplyConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ
      (⨁ i : ℕ, ℚ ⊗[ℤ] Additive (π_ (i+2) (fibre π b) y)))
    (cohomology : Module.Finite ℚ (⨁ i : ℕ, H ℚ (fibre π b) i))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (betti (fibre π b) i : ℤ))
    (base : ∀ i, FiniteDimensional ℚ (H ℚ B i)) (n : ℕ) :
    betti E n = ∑ p ∈ Finset.range (n+1), betti B p * betti (fibre π b) (n-p) := by
  sorry

end Halperin

namespace Halperin.Algebraic
open MvPolynomial
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A}

/-- A weighted Artinian complete intersection. The degree-d part of the
quotient consists of classes with a homogeneous representative of weight d. -/
def WeightedCI (V : ℤ → Submodule k A) : Prop :=
  FiniteDimensional k A ∧
  ∃ (ι : Type u) (_ : Fintype ι) (w : ι → ℤ) (F : List (MvPolynomial ι k)),
    (∀ i, 0 < w i) ∧ (∀ f ∈ F, ∃ d : ℤ, IsWeightedHomogeneous w f d) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial ι k) F ∧ F.length = Fintype.card ι ∧
    ∃ e : A ≃ₐ[k] (MvPolynomial ι k ⧸ Ideal.ofList F), ∀ d x,
      x ∈ V d ↔ ∃ f, IsWeightedHomogeneous w f d ∧ Ideal.Quotient.mk (Ideal.ofList F) f = e x

/-- Characteristic zero or a finite field of characteristic greater than
the dimension of the algebra. -/
def FieldRange (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop :=
  CharZero k ∨ ∃ p : ℕ, p.Prime ∧ CharP k p ∧ Finite k ∧ Module.finrank k A < p

/-- Every derivation of strictly negative weight vanishes. -/
theorem negative_derivation (h : WeightedCI V) (field : FieldRange k A)
    (D : Derivation k A A) {s : ℤ} (hs : 0 < s)
    (shift : ∀ d, ∀ x ∈ V d, D x ∈ V (d - s)) : D = 0 := by
  sorry

/-- A weight-zero derivation vanishes if its underlying linear map is nilpotent. -/
theorem nilpotent_derivation (h : WeightedCI V) (field : FieldRange k A)
    (D : Derivation k A A) (nil : IsNilpotent D.toLinearMap)
    (stable : ∀ d, ∀ x ∈ V d, D x ∈ V d) : D = 0 := by
  sorry

/-- The subgroup of invertible linear maps preserving multiplication and grading. -/
def gradedAut (V : ℤ → Submodule k A) : Subgroup (A ≃ₗ[k] A) where
  carrier := {g | (∀ x y, g (x * y) = g x * g y) ∧ ∀ d x, g x ∈ V d ↔ x ∈ V d}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := fun {g f} hg hf => ⟨fun x y => by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [hf.1, hg.1], fun d x => (hg.2 d (f x)).trans (hf.2 d x)⟩
  inv_mem' := by
    intro g hg
    constructor
    · intro x y
      change g.symm (x * y) = g.symm x * g.symm y
      apply g.injective
      rw [hg.1, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
    · intro d x
      exact (hg.2 d (g.symm x)).symm.trans (by rw [g.apply_symm_apply])

/-- Regular functions generated by matrix entries of g and its inverse. -/
def coordinates (G : Subgroup (A ≃ₗ[k] A)) : Subalgebra k (G → k) :=
  Algebra.adjoin k {f | ∃ (x : A) (l : A →ₗ[k] k),
    f = (fun g : G => l (g.val x)) ∨ f = (fun g : G => l ((g⁻¹ : G).val x))}

@[instance_reducible] def zariski {G : Type*} (R : Subalgebra k (G → k)) : TopologicalSpace G where
  IsOpen U := ∀ g ∈ U, ∃ f ∈ R, f g ≠ 0 ∧ ∀ h, f h ≠ 0 → h ∈ U
  isOpen_univ := fun _ _ => ⟨1, R.one_mem, one_ne_zero, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U W hU hW g hg
    obtain ⟨f, hf, nf, u⟩ := hU g hg.1
    obtain ⟨a, ha, na, w⟩ := hW g hg.2
    exact ⟨f * a, R.mul_mem hf ha, mul_ne_zero nf na, fun h nh =>
      ⟨u h (left_ne_zero_of_mul nh), w h (right_ne_zero_of_mul nh)⟩⟩
  isOpen_sUnion := by
    rintro S hS g ⟨U, hu, hg⟩
    obtain ⟨f, hf, ne, h⟩ := hS U hu g hg
    exact ⟨f, hf, ne, fun a ha => ⟨U, hu, h a ha⟩⟩

/-- Laurent polynomial functions on the split torus of rank r. -/
def laurent (k : Type*) [Field k] (r : ℕ) : Subalgebra k ((Fin r → kˣ) → k) :=
  Algebra.adjoin k {f | ∃ i : Fin r, f = (fun t : Fin r → kˣ => (t i : k)) ∨
    f = (fun t : Fin r → kˣ => (((t i)⁻¹ : kˣ) : k))}

/-- Over an algebraically closed field of characteristic zero, the Zariski
identity component of the graded automorphism group is a split torus.
The parametrization and its inverse are regular. -/
theorem identity_component_torus [CharZero k] [IsAlgClosed k] (h : WeightedCI V) :
    ∃ (r : ℕ) (φ : (Fin r → kˣ) →* gradedAut V), Function.Injective φ ∧
      Set.range φ = @connectedComponent _ (zariski (coordinates (gradedAut V))) 1 ∧
      (∀ f ∈ coordinates (gradedAut V), (fun t => f (φ t)) ∈ laurent k r) ∧
      ∀ p ∈ laurent k r, ∃ f ∈ coordinates (gradedAut V), ∀ t, f (φ t) = p t := by
  sorry

open Module CategoryTheory
universe z

/-- An equivariant injection defined over k has an equivariant retraction
over k. The action is tested on all points over a Galois extension K,
which may be an algebraic closure of the rationals. -/
theorem geometric_splitting (h : WeightedCI V)
    (K : Type u) [Field K] [Algebra k K] [IsGalois k K] [CharZero K]
    {β ι κ : Type*} [Fintype β] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Basis β k A) (δ : β → ℤ)
    (ad : ∀ d, V d = Submodule.span k (Set.range fun j : {i // δ i = d} => B j.val)) :
    let G := gradedAut (fun d => (V d).baseChange K)
    let E := B.baseChange K
    let C : Subalgebra k (G → K) := Algebra.adjoin k {f | ∃ i j,
      f = (fun g : G => E.equivFun (g.val (E j)) i) ∨
      f = (fun g : G => E.equivFun ((g⁻¹ : G).val (E j)) i)}
    ∀ {X Y : Rep.{z} K G} (a : Basis ι K X) (b : Basis κ K Y),
      (∀ i j, (fun g => LinearMap.toMatrix a a (X.ρ g) i j) ∈ C) →
      (∀ i j, (fun g => LinearMap.toMatrix b b (Y.ρ g) i j) ∈ C) →
      ∀ (f : X ⟶ Y), Function.Injective f.hom → ∀ F : Matrix κ ι k,
        LinearMap.toMatrix a b f.hom.toLinearMap = F.map (algebraMap k K) →
        ∃ R : Matrix ι κ k, let U := R.map (algebraMap k K)
        U * F.map (algebraMap k K) = 1 ∧
        ∀ g, U * LinearMap.toMatrix b b (Y.ρ g) = LinearMap.toMatrix a a (X.ρ g) * U := by
  sorry

end Halperin.Algebraic

namespace Halperin
open scoped DirectSum
variable {k X B E : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]

variable {A : Type} [CommRing A] [Algebra k A]

/-- Send a cocycle to the image of its class in a presentation of total cohomology. -/
def imageOf (e : (⨁ i : ℕ, H k X i) ≃ₗ[k] A) {n : ℕ} (x : cycles k X n) : A :=
  e (DirectSum.lof k ℕ (H k X) n ((boundaries k X n).mkQ x))

/-- The grading transported along the given linear equivalence. -/
def degree (e : (⨁ i : ℕ, H k X i) ≃ₗ[k] A) : ℤ → Submodule k A
  | .ofNat n => (e.toLinearMap.comp (DirectSum.lof k ℕ (H k X) n)).range
  | .negSucc _ => ⊥

/-- The map e preserves the ordinary singular cup product. Its representative
on a simplex is the product of the values on the front and back faces. -/
def preservesCup (e : (⨁ i : ℕ, H k X i) ≃ₗ[k] A) : Prop :=
  ∀ (i j : ℕ) (x : cycles k X i) (y : cycles k X j) (z : cycles k X (i+j)),
    (∀ σ : Simplex X (i+j),
      let front : Fin (i+1) →o Fin (i+j+1) := ⟨fun a =>
        ⟨a.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ a.isLt) (Nat.le_add_right i j))⟩,
        fun _ _ h => h⟩
      let back : Fin (j+1) →o Fin (i+j+1) :=
        ⟨fun a => ⟨i+a.val, Nat.add_lt_add_left a.isLt i⟩, fun _ _ h => Nat.add_le_add_left h i⟩
      (show k from z.val σ) =
        (show k from x.val (σ.comp (affine front))) * (show k from y.val (σ.comp (affine back)))) →
    imageOf e z = imageOf e x * imageOf e y

/-- If the fibre has even weighted complete-intersection cohomology,
collapse holds in characteristic zero and over finite fields of
characteristic greater than the total cohomology dimension. -/
theorem complete_intersection [PathConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) (e : (⨁ i : ℕ, H k (fibre π b) i) ≃ₗ[k] A) (cup : preservesCup e)
    (ci : Algebraic.WeightedCI (degree e)) (even : ∀ i, Odd i → degree e i = ⊥)
    (field : Algebraic.FieldRange k A) : Collapse k π := by
  sorry

end Halperin
