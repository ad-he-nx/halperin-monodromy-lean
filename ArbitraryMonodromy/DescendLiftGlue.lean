module

public import ArbitraryMonodromy.DescendLiftFace
public import ArbitraryMonodromy.FilteredFaces

@[expose] public section

/-! Relative primitives on all faces glue by extending each by zero.
If a lift is contained in two faces, each primitive is zero there. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : C(Y,X)}
    {p n m q i j : ℕ} {s : Simplex X (p+1)} {V : ModuleCat.{u} k}


lemma subC_other (hi : i < p+2) (hj : j < p+2) (hne : i ≠ j)
    {z : Lift π (side s j) n → V} (hz : Relative z) :
    subC π s (omitAt p i) V n (extendSide s j z) = 0 := by
  funext a
  change extendSide s j z (sub (omitAt p i) a) = 0
  unfold extendSide
  split
  · next h =>
    apply hz
    intro hs
    exact hne (omit_only (by omega : j ≤ p+1) (by omega : i ≤ p+1)
      (g := a.θ) hs (congrArg Lift.θ h.choose_spec)).symm
  · rfl

lemma subC_glue (z : ∀ j, Lift π (side s j) n → V) (hz : ∀ j, j < p+2 → Relative (z j))
    (hi : i < p+2) :
    subC π s (omitAt p i) V n (∑ j ∈ range (p+2), extendSide s j (z j)) = z i := by
  rw [map_sum,sum_eq_single_of_mem i (mem_range.mpr hi),sub_extend]
  intro j hj ne
  exact subC_other hi (mem_range.mp hj) (Ne.symm ne) (hz j (mem_range.mp hj))

lemma relative_of_faces {w : Lift π s n → V}
    (h : ∀ i, i < p+2 → subC π s (omitAt p i) V n w = 0) : Relative w := by
  intro a ha
  unfold Function.Surjective at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  obtain ⟨b,rfl⟩ := lift_away (Nat.le_of_lt_succ i.isLt) a
    (fun t e => hi t (Fin.ext e))
  exact congrFun (h i.val i.isLt) b

/-- A cochain that is relatively exact on each face has a differential
that is relatively exact on the simplex. -/
theorem relExact_d_of_faces (w : Lift π s n → V)
    (h : ∀ i, i < p+2 → RelExact (subC π s (omitAt p i) V n w)) :
    RelExact (d π s V n w) := by
  cases n with
  | zero =>
    exact ⟨w,relative_of_faces h,rfl⟩
  | succ n =>
    have ex (i : ℕ) : ∃ z : Lift π (side s i) n → V, i < p+2 →
        Relative z ∧ d π (side s i) V n z = subC π s (omitAt p i) V (n+1) w := by
      by_cases hi : i < p+2
      · obtain ⟨z,hz⟩ := h i hi
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose z hz using ex
    let y := ∑ j ∈ range (p+2), extendSide s j (z j)
    refine ⟨w - d π s V n y,relative_of_faces ?_,by rw [map_sub,d_d,sub_zero]⟩
    intro i hi
    rw [map_sub,sub_d,show subC π s (omitAt p i) V n y = z i from
      subC_glue z (fun j hj => (hz j hj).1) hi]
    exact sub_eq_zero.mpr (hz i hi).2.symm

end Monodromy.Singular.Lift
