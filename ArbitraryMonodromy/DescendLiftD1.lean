module

public import ArbitraryMonodromy.DescendLiftGlue

@[expose] public section

/-! The first differential on the relative lift classes is the
alternating sum of their extensions from the codimension-one faces. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : C(Y,X)}
    {p n m q i j : ℕ} {s : Simplex X (p+1)} {V : ModuleCat.{u} k}


def sumFaces (e : p + q = n) (u : ℕ → Lift π s q → V) : Lift π s n → V :=
  ∑ j ∈ range (p+2), faceCup π s V (omitAt p j) e (u j)

lemma sumFaces_sub (e : p + q = n) (u : ℕ → Lift π s q → V) (hi : i < p+2) :
    subC π s (omitAt p i) V n (sumFaces e u) =
      baseCup π (side s i) V e (subC π s (omitAt p i) V q (u i)) := by
  rw [sumFaces,map_sum,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [subC_faceCup e i i (by omega) (by omega),ite_eq_left rfl]
  · intro j hj ne
    rw [subC_faceCup e i j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj)),
      ite_eq_right (Ne.symm ne)]

lemma d_sumFaces (e : p + q = n) (u : ℕ → Lift π s q → V)
    (hu : ∀ i, i < p+2 → d π s V q (u i) = 0) :
    d π s V n (sumFaces e u) =
      baseCup π s V (show p+1+q=n+1 by omega) (∑ i ∈ range (p+2), (-1:k)^i • u i) := by
  rw [sumFaces,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  exact d_faceCup e i (Nat.le_of_lt_succ (mem_range.mp hi)) (hu i (mem_range.mp hi))

theorem d1 (e : p + q = n) (z : Lift π s n → V) (u : ℕ → Lift π s q → V)
    (hu : ∀ i, i < p+2 → d π s V q (u i) = 0)
    (hz : ∀ i, i < p+2 → RelExact (subC π s (omitAt p i) V n z -
      baseCup π (side s i) V e (subC π s (omitAt p i) V q (u i)))) :
    RelExact (d π s V n z -
      baseCup π s V (show p+1+q=n+1 by omega) (∑ i ∈ range (p+2), (-1:k)^i • u i)) := by
  rw [← d_sumFaces e u hu,← map_sub]
  apply relExact_d_of_faces
  intro i hi
  rw [map_sub,sumFaces_sub e u hi]
  exact hz i hi

end Monodromy.Singular.Lift
