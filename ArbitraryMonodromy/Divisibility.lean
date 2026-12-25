module

public import ArbitraryMonodromy.Factors

@[expose] public section

/-!
The reduced relation with integral quotients on the actual prefix chart.
This proves the local input for Lemma 4, including the case of nonreduced
intermediate complete intersections.
-/

noncomputable section
namespace Monodromy.Parameters.Generic
open Polynomial Module
universe u
variable {ι k R T : Type u} [Field k] [CommRing R] [IsDomain R] [CommRing T]
    {β : Type*} [Fintype β]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {w : ι → ℤ}
    {h b : MvPolynomial ι k} {r : List (MvPolynomial ι k)}
    {s : R →+* MvPolynomial ι k} {v : β → MvPolynomial ι k}
    (g : Generic J (adjoin s h) T)

lemma axis_mem {O : Type*} [CommRing O] [Algebra R[X] O] [IsLocalization.AtPrime O (line R)]
    [Algebra O T] (map : ∀ a, algebraMap O T (algebraMap R[X] O a) = g.ψ (adjoin s h a))
    (x : O) : algebraMap O T x ∈ g.localRing := by
  obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj (line R).primeCompl x
  refine ⟨d,(line_mem R _).mp d.property,adjoin s h a,?_⟩
  rw [← map, ← map, mul_comm, ← map_mul, e]

variable [Fintype ι] {p : ℕ} [CharP k p] [CharP T p] [Nontrivial T]

lemma small_coeff (A : Parametrized w J (h :: r) v (adjoin s h))
    (B : Parametrized w (cut J h) r v s)
    (small : Fintype.card β < p)
    {m : ℕ} (a : Fin m → S) (da : ∀ i, a i ∈ J.radical) (hb : b ∈ (cut J h).radical)
    (c : Chart.Terms m r.length → T)
    (eq : ∑ l, (g.chart B.free).φ (c l) • (g.chart B.free).gradient (Chart.rows h a r.get l) =
      (g.chart B.free).gradient b) (j : Fin r.length) :
    Small g.localRing (g.ψ h) (Ideal.Quotient.mk (nilradical T)) (c (some (.inr j))) := by
  let O := Localization.AtPrime (line R)
  let F := FractionRing R[X]
  let U := T ⧸ nilradical T
  let φ := Ideal.Quotient.mk (nilradical T)
  let q := φ.comp g.ψ
  let : Algebra F T := g.scalar.toAlgebra
  let : Algebra O T := (g.scalar.comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O F U := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply O F T,
      Ideal.Quotient.mk_algebraMap]
  have : IsReduced U := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  have : CharP F p := g.scalar.charP g.scalar.injective p
  obtain ⟨fin,rank⟩ := g.finite_reduced g.scalar_map A.free
  have map (a : R[X]) : algebraMap O T (algebraMap R[X] O a) = g.ψ (adjoin s h a) := by
    rw [IsScalarTower.algebraMap_apply O F T, ← IsScalarTower.algebraMap_apply R[X] O F]
    exact g.scalar_map a
  have map' (a) : q (adjoin s h a) = algebraMap O U (algebraMap R[X] O a) := by
    rw [RingHom.comp_apply, ← map]
    exact Ideal.Quotient.mk_algebraMap O (nilradical T) _
  have ker (x) (hx : x ∈ J) : q x = 0 := by
    rw [RingHom.comp_apply, (g.kernel x).mpr hx, map_zero]
  have unit : IsUnit (q h) := (g.chart B.free).unit.map φ
  have H (i) : grad q b i = ∑ l, φ (c l) * grad q (Chart.rows h a r.get l) i := by
    have e := congrFun eq.symm i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    exact e
  obtain ⟨n,z,hn,hz,hi⟩ := reduced_estimate A B (rank.trans_lt small) q map' ker unit a
    (fun i => (g.reduced_kernel _).mpr (da i)) hb (φ ∘ c) H j
  let f := (algebraMap O T).codRestrict g.localRing (g.axis_mem map)
  refine ⟨n,z,hn,hz,?_⟩
  exact RingHom.IsIntegralElem.of_comp (f := f) hi

theorem relation (A : Parametrized w J (h :: r) v (adjoin s h))
    (B : Parametrized w (cut J h) r v s)
    (small : Fintype.card β < p)
    {G : Set S} (fin : G.Finite) (gen : Ideal.span G = J.radical) (hb : b ∈ (cut J h).radical) :
    (g.chart B.free).Relation G b := by
  classical
  let := fin.fintype
  let m := Fintype.card G
  let e := (Fintype.equivFin G).symm
  let a : Fin m → S := fun i => (e i).val
  have eq : Set.range a = G := by
    ext x
    refine ⟨?_,fun hx => ?_⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  let C := g.chart B.free
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (g.gradients A B small a (by rwa [eq]) b)
  choose c hc using fun i => Ideal.Quotient.mk_surjective (d i)
  have he : ∑ i, C.φ (c i) • C.gradient (Chart.rows h a r.get i) = C.gradient b := by
    change ∑ i, Ideal.Quotient.mk (nilradical T) (c i) • C.gradient _ = _
    simp only [hc]
    exact hd
  let σ := (Fintype.equivFin (Chart.Terms m r.length)).symm
  refine ⟨_, fun i => Chart.rows h a r.get (σ i), fun i => c (σ i), ?_, ?_⟩
  · intro i
    dsimp only
    cases σ i with
    | none => exact Or.inl rfl
    | some l =>
      cases l with
      | inl l => exact Or.inr (Or.inl (e l).property)
      | inr j =>
        refine Or.inr (Or.inr (g.small_coeff A B small a ?_ hb c he j))
        intro i
        rw [← gen]
        exact Ideal.subset_span (e i).property
  · intro i
    have H := congrFun he.symm i
    rw [← σ.sum_comp (fun j => C.φ (c j) • C.gradient (Chart.rows h a r.get j))] at H
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Chart.gradient] using H

end Monodromy.Parameters.Generic
