module

public import ArbitraryMonodromy.Conormal

@[expose] public section

/-! Dimension, kernel and gradient estimates after passing to the reduced
generic algebra. All the spanning and dimension statements come from the
same free basis of the prefix quotient. -/

noncomputable section
namespace Monodromy.Parameters.Generic
open Module Polynomial
universe u v
variable {ι k : Type u} [Field k] {β : Type*} [Fintype β]
    {T : Type u} [CommRing T] {P : Type v} [CommRing P] [IsDomain P]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {p : P →+* MvPolynomial ι k}
    {b : β → MvPolynomial ι k} (g : Generic J p T)

omit [IsDomain P] in
lemma reduced_kernel (x : S) :
    Ideal.Quotient.mk (nilradical T) (g.ψ x) = 0 ↔ x ∈ J.radical := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  exact exists_congr fun n => by rw [← map_pow, g.kernel]

lemma finite_reduced [Algebra (FractionRing P) T]
    (map : ∀ a : P, algebraMap (FractionRing P) T (algebraMap P (FractionRing P) a) = g.ψ (p a))
    (H : Free J p b) :
    FiniteDimensional (FractionRing P) (T ⧸ nilradical T) ∧
    finrank (FractionRing P) (T ⧸ nilradical T) ≤ Fintype.card β := by
  let F := FractionRing P
  have sp := g.finite_span H map
  have : Module.Finite F T :=
    Module.Finite.of_fg_top (sp ▸ Submodule.fg_span (Set.finite_range _))
  have D := finrank_range_le_card (R := F) (fun i => g.ψ (b i))
  change finrank F (Submodule.span F (Set.range fun i => g.ψ (b i))) ≤ _ at D
  rw [sp, finrank_top] at D
  have hs : Function.Surjective (Ideal.Quotient.mkₐ F (nilradical T)).toLinearMap :=
    Ideal.Quotient.mkₐ_surjective F (nilradical T)
  exact ⟨Module.Finite.of_surjective _ hs, (LinearMap.finrank_le_finrank_of_surjective hs).trans D⟩

variable {R : Type u} [CommRing R] [IsDomain R] {w : ι → ℤ}
    {h : MvPolynomial ι k} {r : List (MvPolynomial ι k)} {s : R →+* MvPolynomial ι k}

theorem gradients (g : Generic J (adjoin s h) T)
    (A : Parametrized w J (h :: r) b (adjoin s h))
    (B : Parametrized w (cut J h) r b s) {d : ℕ} [CharP T d] [Nontrivial T]
    (small : Fintype.card β < d) {m : ℕ} (a : Fin m → S)
    (span : Ideal.span (Set.range a) = J.radical) (x : S) :
    (g.chart B.free).gradient x ∈ Submodule.span (T ⧸ nilradical T)
      (Set.range fun i => (g.chart B.free).gradient (Chart.rows h a r.get i)) := by
  let U := T ⧸ nilradical T
  let : Algebra (FractionRing R[X]) T := g.scalar.toAlgebra
  have : CharP (FractionRing R[X]) d := g.scalar.charP g.scalar.injective d
  obtain ⟨fin, rank⟩ := g.finite_reduced g.scalar_map A.free
  have : IsReduced U := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  let q := (Ideal.Quotient.mk (nilradical T)).comp g.ψ
  let L : Submodule U (ι → U) := Submodule.span U
    (Set.range fun i => grad q (Chart.rows h a r.get i))
  have gen (i : Chart.Terms m r.length) : grad q (Chart.rows h a r.get i) ∈ L :=
    Submodule.subset_span ⟨i, rfl⟩
  apply conormal (q := q) (L := L) (p := adjoin s h) (G := Set.range a)
  · intro c
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    exact congrArg _ (g.scalar_map c)
  · rw [ringChar.eq _ d]
    exact rank.trans_lt small
  · intro y
    rw [span]
    exact g.reduced_kernel y
  · intro c
    apply grad_adjoin _ (A.generated c)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact gen none
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    exact gen (some (.inr i))
  · rintro _ ⟨i, rfl⟩
    exact gen (some (.inl i))

end Monodromy.Parameters.Generic
