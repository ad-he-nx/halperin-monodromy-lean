module

public import ArbitraryMonodromy.DescendModelEquiv
public import ArbitraryMonodromy.DescendRationalEuler
public import ArbitraryMonodromy.DescendRationalTotal
public import ArbitraryMonodromy.FilteredPoincare
public import ArbitraryMonodromy.FilteredTensorSerre
public import ArbitraryMonodromy.ManuscriptFull
public import ArbitraryMonodromy.RationalTopological
public import ArbitraryMonodromy.ScalarRestriction
public import ArbitraryMonodromy.Theorems
public import ArbitraryMonodromy.Torus

/-! Halperin’s conjecture over path-connected and simply connected bases. -/

@[expose] public noncomputable section
namespace Monodromy.Halperin
open Singular Singular.Fib Singular.Hurewicz Module CategoryTheory LocalSystems
open scoped Topology DirectSum TensorProduct unitInterval

/-- Only finitely many Betti numbers are nonzero. Express the Euler
characteristic as their alternating sum starting in degree zero. -/
theorem euler_eq (Y : Type) [TopologicalSpace Y]
    (coh : FiniteDimensional ℚ (⨁ i : ℕ, H ℚ Y i)) :
    Pure.euler (Pure.numbers ℚ Y) =
      ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ) := by
  have hh := (PL.TotalDimension.finite_iff (H ℚ Y)).mp coh
  have fin := hh.1
  obtain ⟨n,h⟩ := PL.TotalDimension.bounded _ hh.2
  rw [PL.euler_sum Y n h]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! hle
  have := h i hle
  apply hi
  change (-1 : ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ) = 0
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {π : C(E,B)}

/-- The stronger local coefficient statement, valid for any path-connected base. -/
theorem local_systems [PathConnectedSpace B] (h : DiskLifting π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ (fibre π b)))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ (fibre π b) i) : ℤ)) :
    h.Conclusion ℚ b := by
  have he := (PL.elliptic_total_iff y).mpr ⟨homotopy, cohomology⟩
  rw [← euler_eq _ cohomology] at pos
  obtain ⟨A,_,_,M,ci,even⟩ := (PL.positive_characterization y).mpr ⟨he,pos⟩
  exact h.conclusion b M ci even (.inl inferInstance)

/-- Cube lifting is the Serre fibration hypothesis.
The conclusion specifies the E₂ terms, the vanishing of every differential
from E₂ onwards, and surjectivity of restriction. No finite type condition
on B or E or simple connectivity of E is needed. -/
theorem simply_connected_base [SimplyConnectedSpace B]
    (h : ∀ (n : ℕ) (f : C((Fin n → I), E)) (g : C(I × (Fin n → I), B)),
      (∀ a, π (f a) = g (0,a)) →
      ∃ F : C(I × (Fin n → I), E), (∀ a, F (0,a) = f a) ∧ ∀ t a, π (F (t,a)) = g (t,a))
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ
      (⨁ i : ℕ, ℚ ⊗[ℤ] Additive (π_ (i+2) (fibre π b) y)))
    (cohomology : FiniteDimensional ℚ (⨁ i : ℕ, H ℚ (fibre π b) i))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ (fibre π b) i) : ℤ)) :
    (∀ p q : ℕ, Nonempty (H ℚ B p ⊗[ℚ] H ℚ (fibre π b) q ≃ₗ[ℚ]
      (((sequence ℚ π).obj (constant B (ModuleCat.of ℚ ℚ))).page 2 le_rfl).X (p,q))) ∧
    (∀ (r : ℤ) (hr : 2 ≤ r) (u v : ℤ × ℤ),
      (((sequence ℚ π).obj (constant B (ModuleCat.of ℚ ℚ))).page r hr).d u v = 0) ∧
    (∀ n, Function.Surjective (mapH ℚ (Vertical.inc π b) n)) := by
  have lift : DiskLifting π := h
  have c := local_systems lift b y homotopy cohomology pos
  refine ⟨?_, c.collapse (Scalar.L ℚ B), ?_⟩
  · intro p q
    have := ((PL.finite_total_iff _).mp cohomology).1 q
    exact ⟨(TensorProduct.comm ℚ _ _).trans (lift.serre.fibreTensor b ℚ p q)⟩
  · intro n x
    apply (c.edge n x).mpr
    intro g
    have hg : g = 𝟙 (FundamentalGroupoid.mk b) :=
      Subsingleton.elim (α := Path.Homotopic.Quotient b b) _ _
    rw [hg]
    exact (lift.serre.condition ℚ).move_id (a := FundamentalGroupoid.mk b) x

/-- In the finite type case, the dimensions agree in each total degree. -/
theorem betti [SimplyConnectedSpace B] (h : DiskLifting π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ (fibre π b)))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ (fibre π b) i) : ℤ))
    (base : ∀ p, FiniteDimensional ℚ (H ℚ B p)) (n : ℕ) :
    finrank ℚ (H ℚ E n) =
      ∑ p ∈ Finset.range (n+1), finrank ℚ (H ℚ B p) * finrank ℚ (H ℚ (fibre π b) (n-p)) :=
  h.serre.betti_of_collapse b base ((PL.finite_total_iff _).mp cohomology).1
    (local_systems h b y homotopy cohomology pos).collapse n

/-- The formulation by negative derivations uses the ordinary singular cup algebra itself. Conjugate the
linear map by the algebra isomorphism furnished by positive ellipticity.
All odd pieces vanish, so the graded Leibniz sign on nonzero inputs is +1. -/
theorem negative_derivation {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ Y))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ))
    (s : ℤ) (hs : 0 < s) (D : Total ℚ Y →ₗ[ℚ] Total ℚ Y)
    (leibniz : ∀ x z, D (x*z) = D x * z + x * D z)
    (shift : ∀ d, ∀ x ∈ grade ℚ Y d, D x ∈ grade ℚ Y (d-s)) : D = 0 := by
  have he := (PL.elliptic_total_iff y).mpr ⟨homotopy, cohomology⟩
  rw [← euler_eq _ cohomology] at pos
  obtain ⟨A,_,_,M,ci,_⟩ := (PL.positive_characterization y).mpr ⟨he,pos⟩
  let e := M.algebraEquiv
  let f := e.toLinearEquiv.toLinearMap.comp (D.comp e.symm.toLinearEquiv.toLinearMap)
  have fe (x) : f (e x) = e (D x) := congrArg (fun z => e (D z)) (e.symm_apply_apply x)
  let δ : Derivation ℚ A A := Derivation.mk' f (by
    intro x z
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective z
    rw [← map_mul, fe, leibniz, map_add, map_mul, map_mul, fe, fe, smul_eq_mul, smul_eq_mul]
    ac_rfl)
  have hz : δ = 0 := by
    apply ci.negative (.inl inferInstance) hs
    intro d x hx
    have hg (i) : M.grade i = (grade ℚ Y i).map e.toLinearEquiv.toLinearMap :=
      Model.grade_map e i
    rw [hg] at hx ⊢
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨D z,shift d z hz,(fe z).symm⟩
  apply LinearMap.ext
  intro x
  apply e.injective
  change e (D x) = e 0
  rw [← fe, map_zero]
  change δ (e x) = 0
  rw [hz]
  rfl

/-- The version with the graded sign on homogeneous products.
For degree -s the sign on an input of degree i is (-1)^(i*s). -/
theorem negative_derivation_graded {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ Y))
    (pos : 0 < ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ))
    (s : ℕ) (hs : 0 < s) (D : Total ℚ Y →ₗ[ℚ] Total ℚ Y)
    (leibniz : ∀ i j (x : H ℚ Y i) (z : H ℚ Y j),
      D (single i x * single j z) = D (single i x) * single j z +
        ((-1 : ℚ)^(i*s)) • (single i x * D (single j z)))
    (shift : ∀ d, ∀ x ∈ grade ℚ Y d, D x ∈ grade ℚ Y (d-s)) : D = 0 := by
  apply negative_derivation y homotopy cohomology pos s (by exact_mod_cast hs) D _ shift
  have he := (PL.elliptic_total_iff y).mpr ⟨homotopy, cohomology⟩
  rw [← euler_eq _ cohomology] at pos
  have even := he.even_iff.mp pos
  let : Ring (Total ℚ Y) := inferInstance
  intro x z
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy,map_add,add_mul,add_mul]
    ac_rfl
  | of i x =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw =>
      rw [mul_add,map_add,hz,hw,map_add,mul_add,mul_add]
      ac_rfl
    | of j z =>
      change D (single i x * single j z) = D (single i x) * single j z +
        single i x * D (single j z)
      rcases Nat.even_or_odd i with h|h
      · rw [leibniz, pow_mul, h.neg_one_pow, one_pow, one_smul]
      · rw [(even i h).elim x 0]
        simp

/-- The complete intersection clause of Theorem 1 for a path-connected base. -/
theorem theorem_one [PathConnectedSpace B] (h : DiskLifting π) (b : B)
    {A : Type} [CommRing A] [Algebra ℚ A] (M : Model ℚ (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) :
    h.Conclusion ℚ b :=
  h.conclusion b M ci even (.inl inferInstance)

/-- Theorem 5 for a path-connected base. -/
theorem theorem_five [PathConnectedSpace B] (h : DiskLifting π) (b : B)
    {k : Type} [Field k] [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    {A : Type} [CommRing A] [Algebra k A] (M : Model k (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) (size : finrank k A < p) :
    h.Conclusion k b :=
  h.conclusion b M ci even (.inr ⟨p,hp.out,inferInstance,inferInstance,size⟩)

end Monodromy.Halperin
