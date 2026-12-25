module

public import ArbitraryMonodromy.Tail
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
Generic localization of S/J at the nonzero elements of a parameter domain P.
Freeness is used to prove injectivity of S/J → T. The scalar map extends
to the fraction field, and a finite spanning set still spans after this
extension.
-/

noncomputable section
namespace Monodromy.Parameters
open scoped nonZeroDivisors
open Module
universe u v
variable {S : Type u} [CommRing S] {P : Type v} [CommRing P] [IsDomain P]
    {β : Type*} [Fintype β] {J : Ideal S} {p : P →+* S} {b : β → S}

structure Generic (J : Ideal S) (p : P →+* S) (T : Type u) [CommRing T] where
  ψ : S →+* T
  kernel : ∀ a, ψ a = 0 ↔ a ∈ J
  unit : ∀ d : P, d ≠ 0 → IsUnit (ψ (p d))
  fraction : ∀ z : T, ∃ d : P, d ≠ 0 ∧ ∃ x : S, ψ (p d) * z = ψ x

lemma Free.denominators (H : Free J p b) :
    P⁰.map ((Ideal.Quotient.mk J).comp p) ≤ (S ⧸ J)⁰ := by
  rintro _ ⟨d, hd, rfl⟩
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.comp_apply, mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (H.regular (mem_nonZeroDivisors_iff_ne_zero.mp hd) _ hz)

theorem Free.generic (H : Free J p b) :
    ∃ (T : Type u) (_ : CommRing T), Nonempty (Generic J p T) := by
  let D := P⁰.map ((Ideal.Quotient.mk J).comp p)
  let T := Localization D
  let φ := algebraMap (S ⧸ J) T
  let ψ := φ.comp (Ideal.Quotient.mk J)
  refine ⟨T, _, ⟨⟨ψ, ?_, ?_, ?_⟩⟩⟩
  · intro a
    have hi : Function.Injective φ := IsLocalization.injective _ H.denominators
    rw [RingHom.comp_apply, ← map_zero φ, hi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  · intro d hd
    exact IsLocalization.map_units T (⟨_, d, mem_nonZeroDivisors_iff_ne_zero.mpr hd,
      rfl⟩ : D)
  · intro z
    obtain ⟨⟨x, d, a, ha, e⟩, eq⟩ := IsLocalization.surj D z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, y, ?_⟩
    subst d
    rw [mul_comm]
    exact eq

namespace Generic
variable {T : Type u} [CommRing T] (A : Generic J p T)

omit [IsDomain P] in
include A in
lemma nontrivial (proper : J ≠ ⊤) : Nontrivial T := by
  suffices A.ψ 1 ≠ 0 from ⟨_, _, this⟩
  rw [Ne, A.kernel]
  exact mt (Ideal.eq_top_iff_one _).mpr proper

def scalar : FractionRing P →+* T :=
  IsLocalization.lift (M := P⁰) (g := A.ψ.comp p)
    (fun d => A.unit _ (mem_nonZeroDivisors_iff_ne_zero.mp d.property))

lemma scalar_map (x : P) : A.scalar (algebraMap P (FractionRing P) x) = A.ψ (p x) :=
  IsLocalization.lift_eq (M := P⁰) (g := A.ψ.comp p) _ _

lemma finite_span (H : Free J p b) [Algebra (FractionRing P) T]
    (map : ∀ a : P, algebraMap (FractionRing P) T (algebraMap P (FractionRing P) a) = A.ψ (p a)) :
    Submodule.span (FractionRing P) (Set.range fun i => A.ψ (b i)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨d, hd, x, e⟩ := A.fraction z
  obtain ⟨c, hc⟩ := H.spans x
  have E := (A.kernel _).mpr hc
  rw [map_sub, sub_eq_zero, combine, map_sum] at E
  let D := algebraMap P (FractionRing P) d
  have ne : D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P (FractionRing P))).mpr hd
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => D⁻¹ * algebraMap P (FractionRing P) (c i), ?_⟩
  have he : D • z = ∑ i, algebraMap P (FractionRing P) (c i) • A.ψ (b i) := by
    simp only [Algebra.smul_def, D, map, e, E, map_mul]
  simp only [mul_smul, ← Finset.smul_sum, ← he, inv_smul_smul₀ ne]

end Generic
end Monodromy.Parameters
