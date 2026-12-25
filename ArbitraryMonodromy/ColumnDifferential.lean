module

public import ArbitraryMonodromy.RowSum

@[expose] public section

/-! The column differential is the sum of the actual page differentials.
Its bidegree and naturality follow from the spectral sequence structure. -/

noncomputable section
namespace Monodromy.Coefficients.SecondPage
open CategoryTheory Module Pages
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    (B : SecondPage p E) (h : Previous E n)

def differential (a : ℤ) (M : Rep.{u} k G) :
    Col P B.H a M →ₗ[k] Col P B.H (a + number n) M :=
  ∑ i ∈ p.degrees,
    (B.encode h M (a+number n) (i+(1-number n))).comp ((d E n M a i).comp (B.decode h M a i))

lemma on_row (a : ℤ) (M : Rep.{u} k G) (i : ℤ) (x : term E n M a i) :
    B.differential h a M (B.encode h M a i x) =
      B.encode h M (a+number n) (i+(1-number n)) (d E n M a i x) := by
  by_cases hi : i ∈ p.degrees
  · rw [differential, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, B.decode_encode]
    · intro j _ hj
      rw [LinearMap.comp_apply, LinearMap.comp_apply, B.read_other M h a i j hj.symm,
        map_zero, map_zero]
  · rw [B.missing M h a i hi x, map_zero, map_zero, map_zero, map_zero]

lemma bidegree (a : ℤ) (M : Rep.{u} k G) (i : ℤ) (x : Col P B.H a M) :
    B.differential h a M (((B.H a).map (out p M i)).hom x) =
      ((B.H (a+number n)).map (out p M (i-(number n-1)))).hom (B.differential h a M x) := by
  rw [← B.rebuild M h a x, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : j = i
  · subst j
    rw [B.same, B.on_row, show i-(number n-1) = i+(1-number n) by omega, B.same]
  · rw [B.other M h a j i he, map_zero, B.on_row,
      B.other M h _ (j+(1-number n)) (i-(number n-1)) (by omega)]

lemma coeff_differential (a : ℤ) {M N : Rep.{u} k G} (f : M ⟶ N) (x : Col P B.H a M) :
    B.differential h a N (((B.H a).map (change P f)).hom x) =
      ((B.H (a+number n)).map (change P f)).hom (B.differential h a M x) := by
  rw [← B.rebuild M h a x, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← B.natural h f, B.on_row, differential_natural, B.on_row, B.natural]

include B h in
lemma quiet_of_zero (zero : ∀ a M x, B.differential h a M x = 0) : Quiet E n := by
  intro M a i
  apply LinearMap.ext
  intro x
  apply B.inj h
  rw [← B.on_row, zero, LinearMap.zero_apply, map_zero]

end Monodromy.Coefficients.SecondPage
