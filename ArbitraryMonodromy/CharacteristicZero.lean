module

public import ArbitraryMonodromy.Specialize
public import ArbitraryMonodromy.Geometry

@[expose] public section

/-!
Characteristic zero reduced to the *same* local input in finite fields.
The fields produced by specialization can be nonprime finite fields.
All equations, order conditions and nonmembership witnesses are transported
inside the proof.
-/

namespace Monodromy
open Filter MvPolynomial Module
universe u v
variable {ι : Type u} [Fintype ι] {k : Type v} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}
    {s : ℤ} {Y : ι → MvPolynomial ι k}

/-- The local branch information for finite fields with the indicated weights
and number of equations. No characteristic-zero hypotheses enter this input. -/
def RowsInFiniteFields (w : ι → ℤ) (len : ℕ) : Prop :=
  ∀ (L : Type v) [Field L] [Finite L] (p : ℕ) [CharP L p] [Fact p.Prime]
    (f : List (MvPolynomial ι L)), f.length = len →
    Presentation w (Ideal.ofList f) f →
    FiniteDimensional L (MvPolynomial ι L ⧸ Ideal.ofList f) →
    finrank L (MvPolynomial ι L ⧸ Ideal.ofList f) < p → HasLocalRows w f p

lemma Presentation.ordered_negative (P : Presentation w (Ideal.ofList F) F) (hs : 0 < s)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s))
    (pres : ∀ a ∈ F, row 1 a Y ∈ Ideal.ofList F) : Ordered F Y := by
  intro l h r e
  have hm : h ∈ F := by simp [e]
  have low : ∀ a ∈ h :: r, ∃ t, wt w h ≤ t ∧ IsWeightedHomogeneous w a t := by
    intro a ha
    refine ⟨_, ?_, P.sorted.homogeneous a (by simp [e, ha])⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · have hpair := P.sorted.order
      rw [e, List.pairwise_append, List.pairwise_cons] at hpair
      exact hpair.2.1.1 a ha
  have hv : ∀ i, IsWeightedHomogeneous w (Y i) ((1 : ℕ) * w i - s) := by simpa using hy
  have hin := pres h hm
  rw [e, Ideal.ofList_append, sup_comm] at hin
  have hp : GradedIdeal w (Ideal.ofList l) := by
    have H := (graded_bot (k := k) w).join (l := l) (fun a ha =>
      ⟨_, P.sorted.homogeneous a (by simp [e, ha])⟩)
    simpa [joinList] using H
  have he : row 1 h Y ∈ thick (Ideal.ofList l) (h :: r) 1 := by simpa [thick] using hin
  exact low_mem P.positive hp low (sub_lt_self _ hs) (row_degree (P.sorted.homogeneous h hm) hv) he

variable [CharZero k]

/-- A nonzero ordered column would survive in a large finite characteristic,
where successive division rules it out. -/
theorem ordered_vanish_zero [FiniteDimensional k (S ⧸ Ideal.ofList F)]
    (P : Presentation w (Ideal.ofList F) F) (rows : RowsInFiniteFields.{u,v} w F.length)
    (ord : Ordered F Y) (hs : 0 ≤ s)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s)) :
    ∀ i, Y i ∈ Ideal.ofList F := by
  intro i
  by_contra hn
  obtain ⟨t, ⟨⟨P', ne, fin, dim, _⟩, ord'⟩, big⟩ :=
    (((Spread.specialize P (hy i) hn).and (Spread.ordered ord)).and
      (Spread.large (k := k) (finrank k (S ⧸ Ideal.ofList F)))).exists
  have data := rows (Spread.K t) (Spread.prime t) (F.map (Spread.pol t))
    (List.length_map _) P' fin (dim.trans_lt big)
  obtain ⟨G, n, setup, branch⟩ := P'.setup data (Spread.isPrime t).out.one_lt
  exact ne (ordered_vanish (Spread.prime t) n setup branch ord' hs
    (fun j => Spread.homogeneous (hy j) t) i)

variable [FiniteDimensional k (MvPolynomial ι k ⧸ I)] {D : Derivation k (MvPolynomial ι k ⧸ I) (MvPolynomial ι k ⧸ I)}

theorem Presentation.negative_zero (P : Presentation w I F)
    (rows : RowsInFiniteFields.{u,v} w F.length) (hs : 0 < s) (hD : HasShift w s D) :
    D = 0 := by
  have e := P.ideal
  subst I
  obtain ⟨Y, lift, hy⟩ := hD.lifts
  have ord := P.ordered_negative hs hy (fun a ha => lift.preserves a (Ideal.subset_span ha))
  exact lift.zero (ordered_vanish_zero P rows ord hs.le hy)

theorem Presentation.nilpotent_zero (P : Presentation w I F)
    (rows : RowsInFiniteFields.{u,v} w F.length) (nil : IsNilpotent D.toLinearMap)
    (hD : HasShift w 0 D) : D = 0 := by
  obtain ⟨L, Y, len, P', lift, hy, ord⟩ := P.reorder nil hD
  have e := P'.ideal
  subst I
  rw [← len] at rows
  exact lift.zero (ordered_vanish_zero P' rows ord le_rfl hy)

end Monodromy
