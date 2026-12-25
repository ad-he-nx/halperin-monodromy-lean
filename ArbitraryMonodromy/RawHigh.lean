module

public import ArbitraryMonodromy.RawRows

@[expose] public section

/-! Filtration by the number of odd factors. It starts at the whole algebra. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

def high (L : List (Od t)) (k : ℤ) := Submodule.span ℚ {x | ∃ i : ℤ, k ≤ i ∧ x ∈ R P L i}

lemma high_row (h : k ≤ m) : R P L m ≤ high P L k :=
  fun _ hx => Submodule.subset_span ⟨_,h,hx⟩

lemma high_anti (h : k ≤ m) : high P L m ≤ high P L k := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi,hx⟩
  exact high_row P (h.trans hi) hx

lemma high_mul {x y : Total A} (hx : x ∈ high P L k) (hy : y ∈ high P L m) :
    x*y ∈ high P L (k+m) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨i,hi,hx⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨j,hj,hy⟩ := hy
      exact high_row P (add_le_add hi hj) (times P (List.Subset.refl L) hx hy)

lemma generator_high (full : ∀ a : Od t, a ∈ L) (a : ι) :
    symbol P a ∈ high P L 0 := by
  rcases Nat.even_or_odd (t a) with h | h
  · have H := poly_zero P (X ⟨a,h⟩) L
    rw [evaluate_X] at H
    exact high_row P le_rfl H
  · exact high_row P zero_le_one (odd_one P (full ⟨a,h⟩))

lemma high_all (full : ∀ a : Od t, a ∈ L) (x : Total A) : x ∈ high P L 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | of i x =>
    change embed A i x ∈ _
    refine P.span (fun n => (high P L 0).comap (embed A n)) ?_ (generator_high P full) ?_ i x
    · have h := poly_zero P 1 L
      rw [map_one] at h
      exact high_row P le_rfl h
    · intro i j n e y z hy hz
      change embed A n (A.mul i j n e y z) ∈ high P L 0
      rw [← embed_mul A e]
      exact high_mul P (k := 0) (m := 0) hy hz

theorem build_surjective (full : ∀ a : Od t, a ∈ L) : Function.Surjective (build P L) := by
  intro x
  have h : high P L 0 ≤ LinearMap.range (build P L) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i,_,z,_,rfl⟩
    exact ⟨z,rfl⟩
  exact h (high_all P full x)

lemma high_project (nd : L.Nodup) {x : space (eqs P L)}
    (hx : build P L x ∈ high P L k) (h : m < k) (l : ℤ) :
    project (wt t) (eqs P L) m l x = 0 := by
  let f := project (wt t) (eqs P L) m l
  have hh : high P L k ≤ (LinearMap.ker f).map (build P L) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i,hi,z,hz,rfl⟩
    exact ⟨z,project_row z hz (ne_of_lt (h.trans_le hi)) l,rfl⟩
  obtain ⟨z,hz,he⟩ := hh hx
  rwa [← build_injective P nd he]

end Monodromy.PL.Raw

