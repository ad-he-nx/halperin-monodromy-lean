module

public import ArbitraryMonodromy.ResidueDerivative
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

@[expose] public section

/-!
Denominators of a field derivation. If the denominator ideal is proper,
take an associated prime. The scaled derivatives have values in this
prime by the residue calculation. The determinant trick then cancels one
more denominator, a contradiction.
-/

namespace Monodromy.Tangent
variable {N K : Type*} [CommRing N] [Field K]
    (φ : N →+* K) (D : Derivation ℤ K K)

def denominators : Ideal N where
  carrier := {a | ∀ x : N, ∃ y : N, φ y = φ a * D (φ x)}
  zero_mem' x := ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨y, hy⟩ := ha x
    obtain ⟨z, hz⟩ := hb x
    exact ⟨y+z, by rw [map_add, hy, hz, map_add, add_mul]⟩
  smul_mem' := by
    intro a b hb x
    obtain ⟨y, hy⟩ := hb x
    exact ⟨a*y, by rw [smul_eq_mul, map_mul, hy, map_mul, mul_assoc]⟩

variable {φ D}

lemma induce (inj : Function.Injective φ) {a : N} (ha : a ∈ denominators φ D) :
    ∃ E : Derivation ℤ N N, ∀ x, φ (E x) = φ a * D (φ x) := by
  choose e he using (show ∀ x : N, ∃ y : N, φ y = φ a * D (φ x) from ha)
  let L : N →+ N :=
    { toFun := e
      map_zero' := inj (by simp [he])
      map_add' := fun x y => inj (by rw [he, map_add, map_add, mul_add, map_add, he, he]) }
  refine ⟨Derivation.mk' L.toIntLinearMap ?_, he⟩
  intro x y
  change e (x*y) = x*e y + y*e x
  apply inj
  rw [he, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, he, he]
  ring

lemma pole_prime [IsNoetherianRing N] (I : Ideal N) (ne : I ≠ ⊤) :
    ∃ (m : Ideal N) (b : N), m.IsPrime ∧ I ≤ m ∧ b ∉ I ∧ ∀ z ∈ m, z*b ∈ I := by
  have hn : Ideal.Quotient.mk I 1 ≠ 0 :=
    fun h => ne ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨m, hm, _⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing N _ hn
  obtain ⟨prime, x, e⟩ := isAssociatedPrime_iff.mp hm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have E (z : N) : z ∈ m ↔ z*b ∈ I := by
    rw [e, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨m,b,prime, fun z hz => (E z).mpr (I.mul_mem_right _ hz), ?_, fun z => (E z).mp⟩
  intro hb
  exact m.notMem_of_isUnit isUnit_one ((E 1).mpr (by rwa [one_mul]))

/-- An abstract criterion allowing removal of all denominators. -/
theorem remove_poles [IsNoetherianRing N] (inj : Function.Injective φ)
    (test : ∀ (m : Ideal N), m.IsPrime → denominators φ D ≤ m →
      ∀ a ∈ denominators φ D, ∀ x, ∃ y ∈ m, φ y = φ a * D (φ x))
    (closed : ∀ (m : Ideal N), m.IsPrime → denominators φ D ≤ m →
      ∀ z : K, (∀ a ∈ m, ∃ y ∈ m, φ y = z * φ a) → ∃ y, φ y = z) :
    ∃ E : Derivation ℤ N N, ∀ x, φ (E x) = D (φ x) := by
  have top : denominators φ D = ⊤ := by
    by_contra h
    obtain ⟨m, b, prime, le, hb, mul⟩ := pole_prime _ h
    apply hb
    intro x
    apply closed m prime le
    intro a ha
    obtain ⟨y, hy, he⟩ := test m prime le _ (mul a ha) x
    refine ⟨y, hy, ?_⟩
    rw [he, map_mul]
    ring
  obtain ⟨E, hE⟩ := induce inj ((Ideal.eq_top_iff_one _).mp top)
  exact ⟨E, fun x => by rw [hE, map_one, one_mul]⟩

end Monodromy.Tangent
