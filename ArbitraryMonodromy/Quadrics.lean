module

public import ArbitraryMonodromy.Example
public import ArbitraryMonodromy.Serre
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

/-! The two quadrics of Section 6 form a homogeneous regular sequence. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

abbrev S := MvPolynomial Bool ℚ
def rel₁ : S := X false * X true
def rel₂ : S := C 2 * X false ^ 2 + X true ^ 2
def equations := [rel₁,rel₂]
def ideal : Ideal S := Ideal.ofList equations
def degree : Bool → ℤ := fun _ => 2

lemma not_factor (i : Bool) : ¬ (X i : S) ∣ rel₂ := by
  intro h
  have he := map_dvd (aeval (fun j => if i = j then (0 : ℚ) else 1)) h
  cases i <;> norm_num [rel₂] at he

theorem regular_tail : RegularTail ⊥ equations := by
  refine ⟨?_,?_,True.intro⟩
  · intro z hz
    rw [Ideal.mem_bot] at hz ⊢
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  · intro z hz
    rw [cut,sup_bot_eq,Ideal.mem_span_singleton,rel₁] at hz ⊢
    have hx : X false ∣ z :=
      (prime_X.dvd_or_dvd ((dvd_mul_right _ _).trans hz)).resolve_left (not_factor _)
    have hy : X true ∣ z :=
      (prime_X.dvd_or_dvd ((dvd_mul_left _ _).trans hz)).resolve_left (not_factor _)
    obtain ⟨w,rfl⟩ := hx
    have hw := (prime_X.dvd_or_dvd hy).resolve_left (fun h => (show true ≠ false by decide) (X_dvd_X.mp h))
    exact mul_dvd_mul_left _ hw

lemma proper : ideal ≠ ⊤ := by
  let f : S →ₐ[ℚ] ℚ := aeval (fun _ : Bool => (0 : ℚ))
  have le : ideal ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    change x ∈ equations at hx
    simp [equations] at hx
    rcases hx with rfl | rfl <;> simp [RingHom.mem_ker, f, rel₁,rel₂]
  intro e
  have h : f 1 = 0 := le ((Ideal.eq_top_iff_one _).mp e)
  exact one_ne_zero ((map_one f).symm.trans h)

theorem regular : RingTheory.Sequence.IsRegular S equations := by
  refine ⟨regular_tail.weak,?_⟩
  change (⊤ : Ideal S) ≠ ideal * ⊤
  rw [Ideal.mul_top]
  exact Ne.symm proper

lemma homogeneous (u : S) (hu : u ∈ equations) : IsWeightedHomogeneous degree u 4 := by
  have e (i) : IsWeightedHomogeneous degree (X i : S) 2 := isWeightedHomogeneous_X _ _ _
  have s (i) : IsWeightedHomogeneous degree ((X i : S)^2) 4 := (e i).pow _
  simp [equations] at hu
  rcases hu with rfl | rfl
  · exact (e false).mul (e true)
  · exact ((s false).C_mul 2).add (s true)

end Monodromy.Pell
