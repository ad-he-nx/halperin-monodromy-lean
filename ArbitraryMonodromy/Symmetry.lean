module

public import ArbitraryMonodromy.Series
public import ArbitraryMonodromy.HomogeneousBasis

@[expose] public section

/-!
The precise duality information used in §5 follows from Hilbert symmetry.
This avoids introducing a separate hypothesis about a Koszul resolution.
-/

noncomputable section
namespace Monodromy.Presentation
open MvPolynomial Hilbert Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

lemma bounded [FiniteDimensional k (S ⧸ I)] (P : Presentation w I F) :
    ∃ t, ∀ i > t, series w I i = 0 := by
  obtain ⟨β, _, b, δ, hb, sp, li, _⟩ :=
    basis_through P.span (isWeightedHomogeneous_one k w)
      (fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨t, ht⟩ := (Set.finite_range δ).bddAbove
  refine ⟨t, fun i hi => ?_⟩
  rw [series, grade_card P.graded hb sp li, Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
  exact ⟨fun j => (not_lt_of_ge (ht ⟨j.val, j.property⟩)) hi⟩

variable [Fintype ι]

lemma series_eq (P : Presentation w I F) :
    series w I = steps (F.map (wt w)) (series w (⊥ : Ideal S)) := by
  have H := presentation_series P.positive (graded_bot _) P.sorted.homogeneous
    (RegularTail.of_weak P.regular)
  rwa [joinList, P.ideal, sup_bot_eq] at H

lemma connected (P : Presentation w I F) : series w I 0 = 1 := by
  rw [P.series_eq, steps_zero (below P.positive _), at_zero _ P.positive]
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (P.sorted.lower x hx)

/-- The formal dimension is the sum of the relation degrees less the sum of
the weights of the variables. -/
def formalDimension (w : ι → ℤ) (F : List S) : ℤ :=
  (F.map (wt w)).sum - (Finset.univ.toList.map w).sum

variable [FiniteDimensional k (MvPolynomial ι k ⧸ I)]

theorem hilbert_symmetry (P : Presentation w I F) (square : F.length = Fintype.card ι) :
    ∀ i, dim w I i = dim w I (formalDimension w F - i) := by
  let l := (Finset.univ : Finset ι).toList
  have vars := variables_series k P.positive l (Finset.nodup_toList _) (by simp [l])
  have eq : steps (l.map w) (series w I) = steps (F.map (wt w)) Hilbert.delta := by
    rw [P.series_eq, commute, vars]
  have len : (F.map (wt w)).length = (l.map w).length := by simp [l, square]
  have pos : ∀ e ∈ l.map w, 0 < e := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact P.positive i
  intro i
  exact Nat.cast_inj (R := ℤ) |>.mp (Hilbert.symmetry len pos (below P.positive I) P.bounded eq i)

/-- A finite minimal homogeneous regular presentation with one relation per
variable satisfies all the graded dimension hypotheses used for interpolation. -/
theorem dimension_duality (P : Presentation w I F) (square : F.length = Fintype.card ι) :
    Duality (piece w I) (formalDimension w F) := by
  refine P.duality ?_ (P.hilbert_symmetry square)
  have he := P.hilbert_symmetry square 0
  rw [sub_zero] at he
  have hc := P.connected
  rw [series, Nat.cast_eq_one] at hc
  exact he.symm.trans hc

end Monodromy.Presentation
