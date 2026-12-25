module

public import ArbitraryMonodromy.FilteredPerturbDGA

@[expose] public section

/-! From a cochain comparison with a rational differential algebra and
a multiplicative polynomial projection to the finite Sullivan data
used in the positivity and collapse theorems. -/

noncomputable section
namespace Monodromy.Pure.Perturbation
open MvPolynomial Module PL
variable {ι : Type} {A : DGA ℚ}
variable {F : List (MvPolynomial ι ℚ × ℤ)} {w : ι → ℤ}
variable (P : Perturbation w F)
    (E : ∀ i : ℕ, columns w F i ≃ₗ[ℚ] A.obj i)
    (ED : ∀ (i : ℕ) (x : columns w F i),
      E (i+1) (P.δ (show (i:ℤ)+1 = ((i+1:ℕ):ℤ) by omega) x) = A.d i (E i x))

variable (π : ∀ i : ℕ, A.obj i →ₗ[ℚ] MvPolynomial ι ℚ)
    (pm : ∀ i j n e x y, π n (A.mul i j n e x y) = π i x * π j y)
    (ep : ∀ (i : ℕ) (x : columns w F i),
      quotientMap w F (i:ℤ) x = Ideal.Quotient.mk (relations F) (π i (E i x)))
    (H : Weights w F)

include ep in
lemma dga_projection (i : ℕ) (x : A.Z i) :
    (P.projection i ((P.dgaEquiv E ED H i).symm (A.toH i x))).val =
      Ideal.Quotient.mk (relations F) (π i x.val) := by
  rw [P.dgaEquiv_symm]
  change quotientMap w F i ((P.dgaCycles E ED i).symm x).val = _
  rw [ep,← P.dgaCycles_val E ED,LinearEquiv.apply_symm_apply]

include pm ep in
lemma dga_projection_cup {i j : ℕ} (a : A.H i) (b : A.H j) :
    (P.projection (i+j : ℕ) ((P.dgaEquiv E ED H (i+j)).symm (A.cup i j a b))).val =
      (P.projection i ((P.dgaEquiv E ED H i).symm a)).val *
        (P.projection j ((P.dgaEquiv E ED H j).symm b)).val := by
  obtain ⟨x,rfl⟩ := A.onto i a
  obtain ⟨y,rfl⟩ := A.onto j b
  rw [A.cup_toH,P.dga_projection E ED π ep,P.dga_projection E ED π ep,
    P.dga_projection E ED π ep,A.cycles_val,pm,map_mul]

open Singular
universe v
variable {Y : Type v} [TopologicalSpace Y]
    (iso : ∀ n : ℕ, Singular.H ℚ Y n ≃ₗ[ℚ] A.H n)
    (cup : ∀ {i j : ℕ} (a : Singular.H ℚ Y i) (b : Singular.H ℚ Y j),
      iso (i+j) (cupH a b) = A.cup i j (iso i a) (iso j b))

def comparison : Comparison P Y where
  iso i := (iso i).trans (P.dgaEquiv E ED H i).symm
  cup {i j} a b := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,cup]
    exact P.dga_projection_cup E ED π pm ep H _ _

variable [Fintype ι]

def data (tower : Sullivan.Deletion (Sullivan.Complex.ofPerturbation P) (relations F)) :
    Sullivan.Data ℚ Y where
  vars := ι
  fintype := inferInstance
  weights := w
  equations := F
  degrees := H
  model := P
  comparison := P.comparison E ED π pm ep H iso cup
  tower := tower

end Monodromy.Pure.Perturbation
