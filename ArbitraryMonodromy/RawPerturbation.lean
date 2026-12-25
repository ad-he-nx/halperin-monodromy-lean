module

public import ArbitraryMonodromy.RawTransfer
public import ArbitraryMonodromy.RawError
public import ArbitraryMonodromy.FilteredPerturbCompare

@[expose] public section

/-! Recovering the filtered Koszul perturbation from the free graded presentation. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

variable (full : ∀ a : Od t, a ∈ L) (nd : L.Nodup) (h : Function.Surjective (build P L))

include full in
lemma error_sum (x : columns (wt t) (eqs P L) k) (hx : ∀ j ≤ i, x j = 0) :
    diff A (pack P L k x) - build P L (d _ (combine _ _ _ x)) ∈ high P L (i+1) := by
  rw [pack,LinearMap.comp_apply,combine_apply,map_sum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ≤ i
  · rw [hx j hj,Submodule.coe_zero,map_zero,map_zero,map_zero,map_zero,sub_zero]
    exact Submodule.zero_mem _
  · have hh := error P full L (List.Subset.refl L) (part_le_row (x j).property)
    exact high_anti P (show (i:ℤ)+1 ≤ j by omega) hh

lemma odd_vanish (x : columns (wt t) (eqs P L) k) (ho : Odd (k+i)) : x i = 0 := by
  apply Subtype.ext
  exact (odd_part (degrees P L).even (degrees P L).parity ho).le (x i).property

include full in
lemma transport_leading (x : columns (wt t) (eqs P L) k) (hx : ∀ j < i, x j = 0) :
    (transport P nd h k x i).val = d _ (x (i+1)).val := by
  by_cases ho : Odd (k+i)
  · have hi : ∀ j ≤ i, x j = 0 := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj|rfl
      · exact hx _ hj
      · exact odd_vanish P x ho
    have H := error_sum P full x hi
    rw [← pack_transport P nd h,pack,LinearMap.comp_apply,← map_sub] at H
    have eq := high_project P nd H (show (i:ℤ) < i+1 by omega) (k+1+i)
    rw [map_sub,combine_project,sub_eq_zero] at eq
    have ed := project_d (i := (↑(i+1:ℕ) : ℤ)) (n := k+↑(i+1:ℕ))
      (degrees P L).homogeneous (combine _ _ _ x)
    rw [combine_project] at ed
    conv_lhs at ed => rw [show (↑(i+1:ℕ):ℤ)-1=i by omega,show k+↑(i+1:ℕ)=k+1+i by omega]
    exact eq.trans ed
  · have he : Even (k+i) := Int.not_odd_iff_even.mp ho
    have hh := he.add_odd (by decide : Odd (1:ℤ))
    rw [odd_vanish P (transport P nd h k x) (show Odd (k+1+i) by rwa [show k+1+i=k+i+1 by omega]),
      odd_vanish P x (i := i+1) (by rwa [Nat.cast_add,Nat.cast_one,← add_assoc]),
      Submodule.coe_zero,Submodule.coe_zero,map_zero]

def perturbation : Perturbation (wt t) (eqs P L) where
  D := transport P nd h
  square _ x := transport_square P nd h x
  leading _ _ x := transport_leading P full nd h x

lemma comparison_d (i : ℕ) (x : columns (wt t) (eqs P L) i) :
    E P nd h (i+1) ((perturbation P full nd h).δ (show (i:ℤ)+1=↑(i+1:ℕ) by omega) x) =
      A.d i (E P nd h i x) := transport_nat P nd h x

lemma comparison_poly (i : ℕ) (x : columns (wt t) (eqs P L) i) :
    Perturbation.quotientMap (wt t) (eqs P L) i x =
      Ideal.Quotient.mk (relations (eqs P L)) (poly P i (E P nd h i x)) := by
  rw [Perturbation.quotientMap_apply,← read_columns P x,← embed_E P nd h,augment_embed]

end Monodromy.PL.Raw

