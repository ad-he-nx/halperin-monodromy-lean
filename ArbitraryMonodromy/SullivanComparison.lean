module

public import ArbitraryMonodromy.PureFinite
public import ArbitraryMonodromy.PurePieces
public import ArbitraryMonodromy.FilteredPerturbEuler
public import ArbitraryMonodromy.FilteredPerturbParity
public import ArbitraryMonodromy.DescendPureBetti

@[expose] public section

/-! Transfer from a filtered polynomial–exterior model to the actual cohomology of a space. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

open Singular Singular.Fib
variable {Y : Type v} [TopologicalSpace Y]

def numbers (k : Type u) [Field k] (Y : Type v) [TopologicalSpace Y] : ℤ → ℕ
  | .ofNat n => finrank k (H k Y n)
  | .negSucc _ => 0

/-- A comparison in cohomology. Only compatibility of cup products
after projection to exterior degree zero is needed. -/
structure Comparison (P : Perturbation w F) (Y : Type v) [TopologicalSpace Y] where
  iso (n : ℕ) : H k Y n ≃ₗ[k] P.Group n
  cup : ∀ {i j : ℕ} (a : H k Y i) (b : H k Y j),
    (P.projection (i+j : ℕ) (iso _ (cupH a b))).val =
      (P.projection i (iso i a)).val * (P.projection j (iso j b)).val

namespace Comparison
variable {P : Perturbation w F} (C : Comparison P Y)

include C in
theorem numbers_eq (H : Weights w F) : numbers k Y = P.β := by
  funext n
  cases n with
  | ofNat n => exact (C.iso n).finrank_eq
  | negSucc n => exact (P.β_negative H (n := .negSucc n) (by omega)).symm

variable [Fintype ι]

include C in
theorem size (H : Weights w F) (full : Full F)
    (pos : 0 < euler (numbers k Y)) : F.length = Fintype.card ι := by
  have := finite_of_full full
  rw [C.numbers_eq H] at pos
  exact P.balanced H.positive H.homogeneous (betti_support H.positive H.homogeneous) pos
    (betti_odd H.even H.parity) H.degrees

def linear (H : Weights w F) (full : Full F)
    (size : F.length = Fintype.card ι) (n : ℕ) :
    Singular.H k Y n ≃ₗ[k] piece w (relations F) n :=
  (C.iso n).trans (P.equiv H.positive H.homogeneous (vanish H.homogeneous full size) _)

lemma linear_cup (H : Weights w F) (full : Full F) (size : F.length = Fintype.card ι)
    {i j : ℕ} (a : Singular.H k Y i) (b : Singular.H k Y j) :
    (C.linear H full size (i+j) (cupH a b)).val =
      (C.linear H full size i a).val * (C.linear H full size j b).val :=
  C.cup a b

def model (H : Weights w F) (full : Full F) (pos : 0 < euler (numbers k Y)) :
    Model k Y (S ⧸ relations F) :=
  byCohomology H.positive H.graded (C.linear H full (C.size H full pos))
    (C.linear_cup H full (C.size H full pos))

lemma model_grade (H : Weights w F) (full : Full F) (pos : 0 < euler (numbers k Y)) :
    (C.model H full pos).grade = piece w (relations F) :=
  byCohomology_grade H.positive H.graded _ (C.linear_cup H full (C.size H full pos))

theorem weighted (H : Weights w F) (full : Full F) (pos : 0 < euler (numbers k Y)) :
    WeightedCI (C.model H full pos).grade := by
  have := finite_of_full full
  rw [C.model_grade]
  exact H.weighted full (C.size H full pos)

theorem even (H : Weights w F) (full : Full F) (pos : 0 < euler (numbers k Y)) :
    ∀ i, Odd i → (C.model H full pos).grade i = ⊥ := by
  rw [C.model_grade]
  exact fun i hi => piece_odd H.even _ i hi

end Comparison


end Monodromy.Pure
