module

public import ArbitraryMonodromy.RawBoundary
public import ArbitraryMonodromy.FilteredRawGrade

@[expose] public section

/-! Transport of the actual differential to polynomial–exterior columns. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

variable (full : ∀ a : Od t, a ∈ L) (nd : L.Nodup) (h : Function.Surjective (build P L))

def pack (L : List (Od t)) (k : ℤ) := (build P L).comp (combine (wt t) (eqs P L) k)

include nd in
lemma pack_inj (k : ℤ) : Function.Injective (pack P L k) :=
  (build_injective P nd).comp (combine_inj _ _ _)

def transport : ∀ k : ℤ, columns (wt t) (eqs P L) k →ₗ[ℚ] columns (wt t) (eqs P L) (k+1)
  | .ofNat n =>
    (E P nd h (n+1)).symm.toLinearMap.comp ((A.d n).comp (E P nd h n).toLinearMap)
  | .negSucc _ => 0

lemma pack_eq (x : columns (wt t) (eqs P L) i) :
    pack P L i x = embed A i (E P nd h i x) := (embed_E P nd h x).symm

lemma transport_nat (x : columns (wt t) (eqs P L) i) :
    E P nd h (i+1) (transport P nd h i x) = A.d i (E P nd h i x) :=
  (E P nd h (i+1)).apply_symm_apply _

lemma pack_transport (x : columns (wt t) (eqs P L) k) :
    pack P L (k+1) (transport P nd h k x) = diff A (pack P L k x) := by
  cases k with
  | negSucc i =>
    have := neg P L (.negSucc i) (by omega)
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero,map_zero]
  | ofNat i =>
    change pack P L (↑(i+1:ℕ)) _ = diff A (pack P L (i:ℤ) x)
    erw [pack_eq P nd h,pack_eq P nd h,transport_nat,diff_embed]

lemma transport_square (x : columns (wt t) (eqs P L) k) :
    transport P nd h (k+1) (transport P nd h k x) = 0 := by
  apply pack_inj P nd
  rw [pack_transport,pack_transport,square,map_zero]

end Monodromy.PL.Raw

