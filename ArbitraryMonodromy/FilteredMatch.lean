module

public import ArbitraryMonodromy.SingularSide

@[expose] public section

/-! The two descriptions of a point on intersecting sides give the
same prescribed value. -/

noncomputable section
namespace Monodromy.Singular.Fib.Slide
open Convexity Semi LocalSystems.SimplexData
open scoped unitInterval
universe w
variable {Y : Type w} [TopologicalSpace Y] {n i j : ℕ}

lemma injective_omit (n i : ℕ) : Function.Injective (omitAt n i) := by
  intro x y he
  have eq := congrArg Fin.val he
  simp only [omit_val] at eq
  apply Fin.ext
  split_ifs at eq <;> omega

lemma delta_weight (i : ℕ) (x : Delta n) (j : Fin (n+1)) :
    (δ n i x).weights (omitAt n i j) = x.weights j :=
  Finsupp.mapDomain_apply_of_injective (injective_omit n i) _ _

lemma injective_delta (n i : ℕ) : Function.Injective (δ n i) := by
  intro x y he
  ext j
  rw [← delta_weight i x j,← delta_weight i y j,he]

lemma match_lt {B : ℕ → C(I × Delta n,Y)} (h : Matching n B)
    (hi : i ≤ j) (hj : j ≤ n) (t : I) (x y : Delta n)
    (e : δ n i x = δ n (j+1) y) : B i (t,x) = B (j+1) (t,y) := by
  have he : x.weights ⟨j,by omega⟩ = 0 := by
    have eq : omitAt n i ⟨j,by omega⟩ = ⟨j+1,by omega⟩ := Fin.ext (by
      simp only [omit_val]; split <;> omega)
    rw [← delta_weight i,eq,e]
    exact (range_δ_iff _ _).mp ⟨_,rfl⟩
  cases n with
  | zero =>
    have : Subsingleton (Fin (0+1)) := ⟨fun _ _ => by omega⟩
    rw [StdSimplex.weights_apply_eq_one] at he
    exact (one_ne_zero he).elim
  | succ n =>
    obtain ⟨z,rfl⟩ := (range_δ_iff _ x).mpr he
    have et := DFunLike.congr_fun (δ_twice n i j hi) z
    have eq : δ n i z = y := injective_delta _ _ (et.trans e)
    subst y
    exact (h i j hi hj t z).symm

lemma match_sides {B : ℕ → C(I × Delta n,Y)} (h : Matching n B)
    (hi : i ≤ n+1) (hj : j ≤ n+1) (t : I) (x y : Delta n)
    (e : δ n i x = δ n j y) : B i (t,x) = B j (t,y) := by
  rcases lt_trichotomy i j with hi'|rfl|hj'
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact match_lt h (by omega) (by omega) t x y e
  · rw [injective_delta _ _ e]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (match_lt h (by omega) (by omega) t y x e.symm).symm

end Monodromy.Singular.Fib.Slide
