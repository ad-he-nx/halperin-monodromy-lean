module

public import ArbitraryMonodromy.Tangent

@[expose] public section

/-! On a field factor, the coefficient of a remaining parameter is the
corresponding tangent derivative. The free basis bounds all polynomial
values integrally before division by the parameter. -/

namespace Monodromy.Parameters
open Filter Module
variable {O K : Type*} [CommRing O] [Field K] [Algebra O K]
    {β : Type*} [Fintype β]

theorem Free.integral_eval {S P : Type*} [CommRing S] [CommRing P] [Algebra P O]
    {J : Ideal S} {p : P →+* S} {b : β → S} (A : Free J p b) (q : S →+* K)
    (ker : ∀ a ∈ J, q a = 0)
    (map : ∀ a, q (p a) = algebraMap O K (algebraMap P O a)) (x : S) : IsIntegral O (q x) := by
  let M := Submodule.span O (Set.range fun i => q (b i))
  have mem (y : S) : q y ∈ M := by
    obtain ⟨c,hc⟩ := A.spans y
    have e := ker _ hc
    rw [map_sub, sub_eq_zero, combine, map_sum] at e
    apply (Submodule.mem_span_range_iff_exists_fun O).mpr
    exact ⟨fun i => algebraMap P O (c i), by simp only [Algebra.smul_def, e, map_mul, map]⟩
  have ne : M ≠ ⊥ := by
    intro h
    have H := mem 1
    rw [h, Submodule.mem_bot, map_one] at H
    exact one_ne_zero H
  apply isIntegral_of_smul_mem_submodule M ne (Submodule.fg_span (Set.finite_range _))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [smul_eq_mul, ← map_mul]
    exact mem _
  | zero => rw [smul_zero]; exact M.zero_mem
  | add y z _ _ hy hz => rw [smul_add]; exact M.add_mem hy hz
  | smul a y _ ih => rw [smul_comm]; exact M.smul_mem a ih

universe u
variable {ι : Type*} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {w : ι → ℤ}
    {h b : MvPolynomial ι k} {r : List (MvPolynomial ι k)} {p : ℕ}

open MvPolynomial in
lemma field_chain [Fintype ι] (q : S →+* K) (D : Derivation ℤ K K)
    (dc : ∀ x : k, D (q (C x)) = 0) (z : S) :
    D (q z) = ∑ i, q (pderiv i z) * D (q (X i)) := by
  classical
  induction z using MvPolynomial.induction_on with
  | C c => simp [dc]
  | add z y hz hy =>
    simp only [map_add, hz, hy, add_mul, Finset.sum_add_distrib]
  | mul_X z i hz =>
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hz]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
      apply_ite q, map_zero, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
      add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

lemma coefficient [Fintype ι] {m : ℕ} (a : Fin m → S) (q : S →+* K)
    (D : Derivation ℤ K K) (dc : ∀ x : k, D (q (MvPolynomial.C x)) = 0)
    (dt : D (q h) = 0) (da : ∀ i, q (a i) = 0) (j : Fin r.length)
    (dual : ∀ i, D (q (r.get i)) = if i = j then 1 else 0)
    (c : Chart.Terms m r.length → K)
    (eq : ∀ i, grad q b i = ∑ l, c l * grad q (Chart.rows h a r.get l) i) :
    D (q b) = c (some (.inr j)) := by
  have e : D (q b) = ∑ l, c l * D (q (Chart.rows h a r.get l)) := by
    rw [field_chain q D dc b]
    unfold grad at eq
    simp only [eq, fun l => field_chain q D dc (Chart.rows h a r.get l), Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  simpa [Fintype.sum_option, Fintype.sum_sum_type, Chart.rows, dt, da, dual, mul_ite, -List.get_eq_getElem] using e

open Polynomial
variable {R : Type u} [CommRing R] [IsDomain R] {s : R →+* MvPolynomial ι k}
    [Algebra R[X] O] [IsLocalization.AtPrime O (line R)]
    {v : β → MvPolynomial ι k}

lemma partial_on_base (B : Parametrized w (cut J h) r v s) (j : Fin r.length) :
    ∃ d : Derivation ℤ O O, d (axis R O) = 0 ∧
      (∀ x : k, ∃ a : R[X], adjoin s h a = MvPolynomial.C x ∧ d (algebraMap R[X] O a) = 0) ∧
      ∀ i, ∃ a : R[X], adjoin s h a = r.get i ∧ d (algebraMap R[X] O a) =
        if i = j then 1 else 0 := by
  obtain ⟨D, dc, dv⟩ := B.partials j
  let : Differential R := ⟨D⟩
  have : Algebra.FormallyEtale R[X] O :=
    Algebra.FormallyEtale.of_isLocalization (line R).primeCompl
  obtain ⟨E, hE⟩ := Tangent.extend O (Differential.mapCoeffs (A := R))
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [axis, hE]
    exact (congrArg (algebraMap R[X] O) (Differential.mapCoeffs_X (A := R))).trans (map_zero _)
  · intro x
    obtain ⟨a, ha, da⟩ := dc x
    refine ⟨C a, (adjoin_C _ _ _).trans ha, (hE _).trans ?_⟩
    refine (congrArg (algebraMap R[X] O) (Differential.mapCoeffs_C a)).trans ?_
    change algebraMap R[X] O (C (D a)) = 0
    rw [da, map_zero, map_zero]
  · intro i
    obtain ⟨a, ha, da⟩ := dv i
    refine ⟨C a, (adjoin_C _ _ _).trans ha, (hE _).trans ?_⟩
    refine (congrArg (algebraMap R[X] O) (Differential.mapCoeffs_C a)).trans ?_
    change algebraMap R[X] O (C (D a)) = _
    simp [da, apply_ite C, apply_ite (algebraMap R[X] O)]

end Monodromy.Parameters
