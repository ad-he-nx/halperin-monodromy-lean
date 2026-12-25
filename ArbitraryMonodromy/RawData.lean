module

public import ArbitraryMonodromy.RawPerturbation
public import ArbitraryMonodromy.SingularGeneratorDeletion
public import ArbitraryMonodromy.SingularGeneratorForms

@[expose] public section

/-! A finite free minimal algebra supplies every hypothesis of the Sullivan structure argument. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

open Singular

variable {Y : Type} [TopologicalSpace Y] [Finite ι] (hm : A.MinimalDifferential)
    (iso : ∀ i : ℕ, H ℚ Y i ≃ₗ[ℚ] A.H i)
    (cup : ∀ {i j : ℕ} (a : H ℚ Y i) (b : H ℚ Y j),
      iso (i+j) (cupH a b) = A.cup i j (iso i a) (iso j b))

def finiteData : Sullivan.Data ℚ Y := by
  classical
  let _ := Fintype.ofFinite ι
  let L : List (Od t) := Finset.univ.toList
  have full : ∀ a : Od t, a ∈ L := fun a => by simp [L]
  have nd : L.Nodup := Finset.nodup_toList _
  have h := build_surjective P full
  let D := perturbation P full nd h
  have pm := fun i j n e x y => poly_mul P (i := i) (j := j) (n := n) e x y
  have tower := P.deletion hm (relations (eqs P L)) (poly P) (poly_unit P) (poly_d P full)
    pm (poly_even P) (poly_odd P) (Sullivan.Complex.ofPerturbation D) (E P nd h)
    (comparison_d P full nd h) (neg P L)
  exact D.data (E P nd h) (comparison_d P full nd h) (poly P) pm
    (comparison_poly P nd h) (degrees P L) iso cup tower

open DGA

def canonical (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [Finite (Minimal.Index (rationalForms Y))] : Sullivan.Data ℚ Y := by
  let P := Minimal.presentation (rationalForms Y) (rational_connected Y).1
  apply finiteData P (Minimal.limit_minimal _) (fun i => (minimalH Y i).symm)
  intro i j a b
  apply (minimalH Y _).injective
  rw [LinearEquiv.apply_symm_apply,minimalH_cup,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Monodromy.PL.Raw

