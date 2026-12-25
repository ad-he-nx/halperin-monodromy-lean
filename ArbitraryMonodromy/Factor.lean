module

public import ArbitraryMonodromy.FieldRows

@[expose] public section

/-! The estimate on each field factor of the generic algebra, phrased
without any choices of uniformizer or residue basis. -/

namespace Monodromy.Parameters
open Polynomial Module Filter
universe u
variable {ι : Type*} [Fintype ι] {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    {β : Type*} [Fintype β] {O F K : Type*} [CommRing O] [IsDomain O] [Field F] [Field K]
    [Algebra R[X] O] [IsLocalization.AtPrime O (line R)]
    [Algebra O F] [IsFractionRing O F] [Algebra F K] [Algebra O K] [IsScalarTower O F K]
    [FiniteDimensional F K]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {w : ι → ℤ}
    {h b : MvPolynomial ι k} {r : List (MvPolynomial ι k)}
    {s : R →+* MvPolynomial ι k} {v : β → MvPolynomial ι k}
    {p : ℕ} [CharP k p] [CharP F p]

theorem factor_estimate (A : Parametrized w J (h :: r) v (adjoin s h))
    (B : Parametrized w (cut J h) r v s)
    (small : finrank F K < p) (q : S →+* K)
    (map : ∀ a, q (adjoin s h a) = algebraMap O K (algebraMap R[X] O a))
    (ker : ∀ a ∈ J, q a = 0)
    {m : ℕ} (a : Fin m → S) (da : ∀ i, q (a i) = 0) (hb : b ∈ (cut J h).radical)
    (c : Chart.Terms m r.length → K)
    (eq : ∀ i, grad q b i = ∑ l, c l * grad q (Chart.rows h a r.get l) i)
    (j : Fin r.length) :
    ∀ᶠ n : ℕ in atTop, ∃ z, c (some (.inr j)) ^ n = q h * z ∧ IsIntegral O z := by
  have : IsDiscreteValuationRing O := axis_dvr R O
  have : Algebra.IsSeparable F K :=
    Algebra.IsSeparable.of_isIntegral_of_finrank_lt F (by rwa [ringChar.eq F p])
  obtain ⟨d, dt, dc, dv⟩ := partial_on_base (O := O) B j
  obtain ⟨D, hd⟩ := Tangent.extend_fraction F K d
  have ht : q h = algebraMap O K (axis R O) := (congrArg q (adjoin_X s h)).symm.trans (map X)
  have old : D (q h) = 0 := by rw [ht, hd, dt, map_zero]
  have base (x : k) : D (q (MvPolynomial.C x)) = 0 := by
    obtain ⟨y,hy,dy⟩ := dc x
    rw [← hy, map, hd, dy, map_zero]
  have dual (i) : D (q (r.get i)) = if i = j then 1 else 0 := by
    obtain ⟨y,hy,dy⟩ := dv i
    rw [← hy, map, hd, dy, apply_ite (algebraMap O K), map_one, map_zero]
  have e := coefficient a q D base old da j dual c eq
  have tame (i : ℕ) (hi : 0 < i) (hp : i < p) : IsUnit (i : O) := by
    have ne : (i : k) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt hi hp
      ((CharP.cast_eq_zero_iff k p _).mp h0)
    obtain ⟨f,_⟩ := B.constants
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr ne).map ((algebraMap R[X] O).comp (C.comp f))
  obtain ⟨l,hl⟩ := hb
  obtain ⟨y,hy⟩ := cut_iff.mp hl
  have hy' := ker _ hy
  rw [map_sub, map_pow, map_mul, ht, sub_eq_zero] at hy'
  rw [← e, ht]
  exact Tangent.vanish small (axis_prime R O).ne_zero (axis_local R) (axis_clears R)
    tame dt hd (A.free.integral_eval q ker map b) (A.free.integral_eval q ker map y) hy'

end Monodromy.Parameters
