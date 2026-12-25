module

public import ArbitraryMonodromy.Triangular
public import ArbitraryMonodromy.Bridge
public import ArbitraryMonodromy.PrimeOrder

@[expose] public section

/-!
Reductions from a minimal homogeneous complete-intersection presentation.
The remaining input in positive characteristic is local geometry for each
sorted presentation (including the presentation chosen for a nilpotent D).
-/

namespace Monodromy
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}
    {s : ℤ} {p : ℕ}

structure Presentation (w : ι → ℤ) (I : Ideal S) (F : List S) : Prop where
  positive : ∀ i, 0 < w i
  proper : I ≠ ⊤
  minimal : Minimal I
  ideal : Ideal.ofList F = I
  sorted : Sorted w 1 F
  regular : RingTheory.Sequence.IsWeaklyRegular S F

namespace Presentation

lemma graded (P : Presentation w I F) : GradedIdeal w I := by
  have hh := (graded_bot (k := k) w).join (l := F)
    (fun z hz => ⟨_, P.sorted.homogeneous z hz⟩)
  simpa [joinList, P.ideal] using hh

lemma span (_P : Presentation w I F) : ⨆ i, piece w I i = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← sum_weightedHomogeneousComponent w f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f), map_sum]
  apply Submodule.sum_mem
  intro i _
  exact (le_iSup (piece w I) i)
    (mem_piece.mpr ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _, rfl⟩)

lemma disjoint (P : Presentation w I F) (i j : ℤ) (hne : i ≠ j) :
    Disjoint (piece w I i) (piece w I j) := by
  apply Submodule.disjoint_def.mpr
  intro x hi hj
  obtain ⟨a, ha, rfl⟩ := mem_piece.mp hi
  obtain ⟨b, hb, e⟩ := mem_piece.mp hj
  have h : a - b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e, sub_self]
  have hc := P.graded h i
  rw [map_sub] at hc
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simpa only [component, ha.weightedHomogeneousComponent_same,
    hb.weightedHomogeneousComponent_ne _ hne, sub_zero] using hc

/-- Only the dimension data from the perfect pairing remain to be supplied. -/
lemma duality (P : Presentation w I F) {m : ℤ} (top : finrank k (piece w I m) = 1)
    (symm : ∀ i, finrank k (piece w I i) = finrank k (piece w I (m - i))) :
    Duality (piece w I) m where
  span := P.span
  separate := P.disjoint
  products := by
    intro i j x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_piece.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_piece.mp hy
    exact mem_piece.mpr ⟨_, ha.mul hb, map_mul _ _ _⟩
  top := top
  symmetry := symm

variable [Fintype ι]

theorem reorder (P : Presentation w I F) {D : Derivation k (S ⧸ I) (S ⧸ I)}
    (nil : IsNilpotent D.toLinearMap) (shift : HasShift w 0 D) :
    ∃ (L : List S) (Y : ι → S), L.length = F.length ∧ Presentation w I L ∧ Lifts D Y ∧
      (∀ i, IsWeightedHomogeneous w (Y i) (w i - 0)) ∧ Ordered L Y := by
  obtain ⟨Y, lift, hy⟩ := shift.lifts
  have hy' : ∀ i, IsWeightedHomogeneous w (Y i) (w i) := by simpa using hy
  have localNil := lift.locally_nilpotent nil P.minimal P.positive hy'
  obtain ⟨L, len, so, reg, full, ord⟩ := triangularize P.positive P.proper hy'
    lift.preserves localNil (graded_bot w) (by decide : (0 : ℤ) < 1)
    P.sorted (RegularTail.of_weak P.regular) (by simp [joinList, P.ideal])
  rw [joinList, sup_bot_eq] at full
  refine ⟨L, Y, len, ⟨P.positive, P.proper, P.minimal, full, so, reg.weak⟩, lift, hy, ?_⟩
  intro l h r e
  have ho := ord l h r e
  rw [joinList, sup_bot_eq] at ho
  exact ho

end Presentation

/-- The test sets for one ordered presentation. The hypothesis on local rows
is the part of §3 through the reduced gradient relation and its coefficient bound. -/
def HasLocalRows (w : ι → ℤ) (F : List S) (p : ℕ) : Prop :=
  ∃ G : List S → Set S, G [] = ∅ ∧ (∀ i, X i ∈ G F) ∧
    (∀ l h r, F = l ++ h :: r → ∀ a ∈ G l, Below w (wt w h) a) ∧ LocalRows p F G

/-- Different derivations may require different ordered equations. -/
def BranchInput (w : ι → ℤ) (I : Ideal S) (len p : ℕ) : Prop :=
  ∀ L, L.length = len → Presentation w I L → HasLocalRows w L p

variable [Fintype ι]

lemma Presentation.setup (P : Presentation w I F) (rows : HasLocalRows w F p) (hp : 1 < p) :
    ∃ G n, Setup w F (wt w) G ∧ BranchFamily F G (p ^ (n : ℕ)) := by
  obtain ⟨G, init, term, test, localRows⟩ := rows
  obtain ⟨n, hn⟩ := localRows.common hp
  refine ⟨G, n, ⟨P.positive, P.regular, ?_, ?_, ?_, test, init, term⟩, hn⟩
  · intro h hh
    exact ⟨lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (P.sorted.lower h hh),
      P.sorted.homogeneous h hh⟩
  · intro l h r e
    have H := P.sorted.order
    rw [e, List.pairwise_append, List.pairwise_cons] at H
    exact H.2.1.1
  · intro h hh
    have hi : h ∈ I := by rw [← P.ideal]; exact Ideal.subset_span hh
    exact P.minimal.below P.positive hi (P.sorted.homogeneous h hh)

/-- The strictly negative clause of Theorem 2 from a single presentation. -/
theorem Presentation.negative (p : ℕ) [ExpChar k p] [PerfectRing k p] (hp : 1 < p)
    (P : Presentation w I F) (rows : HasLocalRows w F p)
    {D : Derivation k (S ⧸ I) (S ⧸ I)} (hs : 0 < s) (hD : HasShift w s D) : D = 0 := by
  obtain ⟨G, n, setup, branches⟩ := P.setup rows hp
  have eq := P.ideal
  subst I
  exact negative_derivation_zero p n setup branches hs hD

/-- The nilpotent weight-zero clause of Theorem 2. Ordering is constructed here,
rather than assumed for the given derivation. -/
theorem Presentation.nilpotent (p : ℕ) [ExpChar k p] [PerfectRing k p] (hp : 1 < p)
    (P : Presentation w I F) (rows : BranchInput w I F.length p)
    {D : Derivation k (S ⧸ I) (S ⧸ I)} (nil : IsNilpotent D.toLinearMap)
    (hD : HasShift w 0 D) : D = 0 := by
  obtain ⟨L, Y, len, P', lift, hy, ord⟩ := P.reorder nil hD
  obtain ⟨G, n, setup, branches⟩ := P'.setup (rows _ len P') hp
  apply lift.zero
  rw [← P'.ideal]
  exact ordered_vanish p n setup branches ord le_rfl hy

end Monodromy
