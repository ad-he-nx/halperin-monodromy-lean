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
public import ArbitraryMonodromy.Halperin
public import ArbitraryMonodromy.ScalarExtension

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

open Monodromy

/-- A zero arrow in the quotient of cycles gives a correction one column
further into the filtration. -/
private theorem representative (A : Filtered.{0,0} k) (r : ℤ) (i j : ℤ × ℤ)
    (e : Filtered.Rel r i j) (v : A.arrow r i j = 0) (x : A.C) (hx : x ∈ A.Z r i) :
    ∃ z ∈ A.F (i.1+1) (Filtered.total i), A.d x - A.d z ∈ A.F (i.1+r+1) (Filtered.total i+1) := by
  rw [A.arrow_eq e] at v
  have h : A.δ e = 0 := congrArg ModuleCat.Hom.hom v
  let w : A.Z r i := ⟨x,hx⟩
  have hc : A.δ e (A.cl r i w) = 0 := by rw [h, LinearMap.zero_apply]
  rw [A.δ_cl e, Filtered.cl_zero] at hc
  obtain ⟨z,hz,hrem⟩ := Filtered.memB.mp hc
  rw [← e.fst, ← e.degree, show i.1+r+1-r = i.1+1 by omega, add_sub_cancel_right] at hz
  rw [← e.fst, ← e.degree] at hrem
  exact ⟨z,hz,hrem⟩

private theorem from_pages {π : C(E, B)}
    (c : Monodromy.Pages.Collapse (Singular.sequence k π).obj) : Collapse k π := by
  intro L r hr p n M x hx hdx
  let A := Singular.complex k π L
  let D := Singular.totalCochains k π
  let i : ℤ × ℤ := (p,(n:ℤ)-p)
  let j := i + (r,1-r)
  have et : Filtered.total i = n := by dsimp [Filtered.total, i]; omega
  have hv : A.arrow r i j = 0 := c L r hr i j
  have hm : D.pack L n x ∈ A.Z r i := by
    apply Filtered.memZ.mpr
    rw [et]
    constructor
    · exact (Singular.filtrationData k π).pack_mem (L := L) (i := n) (p := p) (x := x) rfl hx
    · change D.diff (D.pack L n x) ∈ A.F (p+r) ((n:ℤ)+1)
      erw [D.diff_pack (L := L) n x]
      exact (Singular.filtrationData k π).pack_mem (L := L) (i := n+1)
        (p := p+r) (x := D.d n L x) (by omega) hdx
  obtain ⟨z,hz,hrem⟩ := representative A r i j rfl hv _ hm
  rw [et] at hz hrem
  change D.diff (D.pack L n x) - D.diff z ∈ A.F (p+r+1) ((n:ℤ)+1) at hrem
  erw [D.diff_pack (L := L) n x] at hrem
  have ht := ((Singular.mem_F π (L := L)).mp hrem (n+1)).1
  change D.pack L (n+1) (D.d n L x) (n+1) - D.diff z (n+1) ∈
    Singular.filtration π (p+r+1) (n+1) M at ht
  erw [D.pack_same,D.diff_succ] at ht
  exact ⟨z n,((Singular.mem_F π (L := L)).mp hz n).1,ht⟩

/-- The submodule of boundaries is the range of the preceding differential
with codomain restricted to cocycles. -/
private theorem boundaries_eq (k X : Type) [Field k] [TopologicalSpace X] (n : ℕ) :
    boundaries k X n = (Singular.D k X).boundaries n (Singular.Scalar.L k X) := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,congrArg Subtype.val hx⟩

private def cohomologyEquiv (k X : Type) [Field k] [TopologicalSpace X] (n : ℕ) :
    H k X n ≃ₗ[k] Singular.H k X n :=
  Submodule.quotEquivOfEq _ _ (boundaries_eq k X n)

private lemma finite_total (X : Type) [TopologicalSpace X] (h : Module.Finite ℚ (⨁ i : ℕ, H ℚ X i)) :
    Module.Finite ℚ (⨁ i : ℕ, Singular.H ℚ X i) := by
  let e := DirectSum.congrLinearEquiv (cohomologyEquiv ℚ X)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

private lemma betti_eq (X : Type) [TopologicalSpace X] (i : ℕ) :
    betti X i = finrank ℚ (Singular.H ℚ X i) :=
  (cohomologyEquiv ℚ X i).finrank_eq

private lemma positive_euler (X : Type) [TopologicalSpace X]
    (h : 0 < ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (betti X i : ℤ)) :
    0 < ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (finrank ℚ (Singular.H ℚ X i) : ℤ) := by
  simpa only [betti_eq] using h

/-- For a positively elliptic fibre, collapse holds for all rational local
systems pulled back from a path-connected base, with arbitrary monodromy. -/
theorem arbitrary_monodromy [PathConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ
      (⨁ i : ℕ, ℚ ⊗[ℤ] Additive (π_ (i+2) (fibre π b) y)))
    (cohomology : Module.Finite ℚ (⨁ i : ℕ, H ℚ (fibre π b) i))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (betti (fibre π b) i : ℤ)) :
    Collapse ℚ π := by
  have lift : Monodromy.Singular.Fib.DiskLifting π := h
  exact from_pages (Monodromy.Halperin.local_systems lift b y homotopy
    (finite_total _ cohomology) (positive_euler _ pos)).collapse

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
  have surj := (Monodromy.Halperin.simply_connected_base (π := π) h b y homotopy
    (finite_total _ cohomology) (positive_euler _ pos)).2.2 n
  have inj : Function.Injective (Singular.Vertical.inc π b) := Subtype.val_injective
  obtain ⟨w, hw⟩ := Singular.Scalar.lift_cycle (Singular.Vertical.inc π b) inj surj z
  exact ⟨w,fun τ => congrFun (congrArg Subtype.val hw) τ⟩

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
  let _ : ∀ i, FiniteDimensional ℚ (H ℚ B i) := base
  have base' (i : ℕ) : FiniteDimensional ℚ (Singular.H ℚ B i) :=
    Module.Finite.of_surjective (cohomologyEquiv ℚ B i).toLinearMap (cohomologyEquiv ℚ B i).surjective
  have lift : Singular.Fib.DiskLifting π := h
  simpa only [betti_eq] using
    Monodromy.Halperin.betti lift b y homotopy (finite_total _ cohomology)
      (positive_euler _ pos) base' n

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

private theorem presentation (h : WeightedCI V) : Monodromy.WeightedCI V := by
  obtain ⟨fin, ι, inst, w, F, pos, hom, reg, len, e, mem⟩ := h
  exact ⟨fin, ι, inst, w, F, pos, hom, reg, len, ⟨⟨e, fun d x =>
    Monodromy.mem_piece.trans (mem d x).symm⟩⟩⟩

/-- Every derivation of strictly negative weight vanishes. -/
theorem negative_derivation (h : WeightedCI V) (field : FieldRange k A)
    (D : Derivation k A A) {s : ℤ} (hs : 0 < s)
    (shift : ∀ d, ∀ x ∈ V d, D x ∈ V (d - s)) : D = 0 :=
  (presentation h).negative field hs shift

/-- A weight-zero derivation vanishes if its underlying linear map is nilpotent. -/
theorem nilpotent_derivation (h : WeightedCI V) (field : FieldRange k A)
    (D : Derivation k A A) (nil : IsNilpotent D.toLinearMap)
    (stable : ∀ d, ∀ x ∈ V d, D x ∈ V d) : D = 0 :=
  (presentation h).nilpotent field nil (fun d x hx => by
    rw [sub_zero]
    exact stable d x hx)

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

private theorem gradedAut_eq (V : ℤ → Submodule k A) :
    gradedAut V = Monodromy.Transfer.group V := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨mul, mem⟩
    refine ⟨⟨mul, fun d x hx => ?_⟩, ⟨?_, fun d x hx => ?_⟩⟩
    · rw [sub_zero]
      exact (mem d x).mpr hx
    · exact ((gradedAut V).inv_mem (show g ∈ gradedAut V from ⟨mul, mem⟩)).1
    · rw [sub_zero]
      exact (mem d (g.symm x)).mp (by rwa [g.apply_symm_apply])
  · rintro ⟨hg, hi⟩
    refine ⟨hg.mul, fun d x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h : g.symm (g x) ∈ V (d - 0) := hi.shift d (g x) hx
      rwa [sub_zero, g.symm_apply_apply] at h
    · have h : g x ∈ V (d - 0) := hg.shift d x hx
      rwa [sub_zero] at h

/-- Over an algebraically closed field of characteristic zero, the Zariski
identity component of the graded automorphism group is a split torus.
The parametrization and its inverse are regular. -/
theorem identity_component_torus [CharZero k] [IsAlgClosed k] (h : WeightedCI V) :
    ∃ (r : ℕ) (φ : (Fin r → kˣ) →* gradedAut V), Function.Injective φ ∧
      Set.range φ = @connectedComponent _ (zariski (coordinates (gradedAut V))) 1 ∧
      (∀ f ∈ coordinates (gradedAut V), (fun t => f (φ t)) ∈ laurent k r) ∧
      ∀ p ∈ laurent k r, ∃ f ∈ coordinates (gradedAut V), ∀ t, f (φ t) = p t := by
  rw [gradedAut_eq]
  obtain ⟨T⟩ := (presentation h).identity_torus
  exact ⟨T.rank, T.param, T.injective, T.image, T.regular, T.inverse⟩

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
  rw [gradedAut_eq]
  intro G E C X Y a b hx hy f inj F entries
  exact (presentation h).geometric_splitting (K := K) (B := B) (δ := δ) ad
    (X := X) (Y := Y) a b hx hy f inj F entries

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

open Monodromy

private def libraryModel (e : (⨁ i : ℕ, H k X i) ≃ₗ[k] A) (cup : preservesCup e) :
    Singular.Fib.Model k X A where
  equiv := (DirectSum.congrLinearEquiv (fun i => (cohomologyEquiv k X i).symm)).trans e
  cup := by
    intro i j x y
    obtain ⟨a,rfl⟩ := (Singular.D k X).onto i (Singular.Scalar.L k X) x
    obtain ⟨b,rfl⟩ := (Singular.D k X).onto j (Singular.Scalar.L k X) y
    let z := (Singular.D k X).cycleCup (Singular.scalarPair k X) i j (i+j) rfl a b
    have move {n : ℕ} (w : Singular.Scalar.Z k X n) :
        ((DirectSum.congrLinearEquiv (fun m => (cohomologyEquiv k X m).symm)).trans e)
          (Singular.Fib.single n (Singular.Scalar.cls w)) = imageOf e w :=
      congrArg e (DirectSum.lmap_lof (fun i => (cohomologyEquiv k X i).symm.toLinearMap)
        n (Singular.Scalar.cls w))
    exact (move z).trans ((cup i j a b z (fun _ => rfl)).trans
      (congrArg₂ (· * ·) (move a).symm (move b).symm))

private theorem libraryGrade (e : (⨁ i : ℕ, H k X i) ≃ₗ[k] A) (cup : preservesCup e) :
    (libraryModel e cup).grade = degree e := by
  funext t
  cases t with
  | negSucc _ => rfl
  | ofNat n =>
    apply Submodule.ext
    intro x
    have move (y : Singular.H k X n) :
        (libraryModel e cup).embed n y =
          e (DirectSum.lof k ℕ (H k X) n ((cohomologyEquiv k X n).symm y)) :=
      congrArg e (DirectSum.lmap_lof (fun i => (cohomologyEquiv k X i).symm.toLinearMap) n y)
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(move y).symm⟩
    · rintro ⟨y,rfl⟩
      refine ⟨cohomologyEquiv k X n y, ?_⟩
      rw [move, LinearEquiv.symm_apply_apply]
      rfl

/-- If the fibre has even weighted complete-intersection cohomology,
collapse holds in characteristic zero and over finite fields of
characteristic greater than the total cohomology dimension. -/
theorem complete_intersection [PathConnectedSpace B] (π : C(E, B)) (h : Serre π)
    (b : B) (e : (⨁ i : ℕ, H k (fibre π b) i) ≃ₗ[k] A) (cup : preservesCup e)
    (ci : Algebraic.WeightedCI (degree e)) (even : ∀ i, Odd i → degree e i = ⊥)
    (field : Algebraic.FieldRange k A) : Collapse k π := by
  have lift : Singular.Fib.DiskLifting π := h
  have hi := Algebraic.presentation ci
  rw [← libraryGrade e cup] at hi even
  exact from_pages (lift.conclusion b (libraryModel e cup) hi even field).collapse

end Halperin

#print axioms Halperin.arbitrary_monodromy
#print axioms Halperin.cocycle_extension
#print axioms Halperin.betti_formula
#print axioms Halperin.Algebraic.negative_derivation
#print axioms Halperin.Algebraic.nilpotent_derivation
#print axioms Halperin.Algebraic.identity_component_torus
#print axioms Halperin.Algebraic.geometric_splitting
#print axioms Halperin.complete_intersection
