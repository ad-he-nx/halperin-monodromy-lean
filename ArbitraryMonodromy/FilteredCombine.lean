module

public import ArbitraryMonodromy.FilteredRows

@[expose] public section

/-! The column decomposition is faithful in each total degree.
Both the unrestricted exterior rows and the bigraded components span
the algebraic Koszul space. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i j n : ℤ} {w : ι → ℤ}

def combine (w : ι → ℤ) (F : Seq) (n : ℤ) : columns w F n →ₗ[k] space F :=
  ∑ i ∈ Finset.range (F.length+1), (part w F i (n+i)).subtype.comp (LinearMap.proj i)

lemma combine_apply (x : columns w F n) :
    combine w F n x = ∑ i ∈ Finset.range (F.length+1), (x i).val := by
  rw [combine,LinearMap.sum_apply]
  rfl

lemma combine_project (x : columns w F n) (i : ℕ) :
    project w F i (n+i) (combine w F n x) = (x i).val := by
  rw [combine_apply,map_sum,Finset.sum_eq_single i]
  · exact project_of_mem (x i).property
  · intro j _ hj
    exact project_row _ (part_le_row (x j).property) (by omega) _
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Perturbation.columns_top x i (by omega),Submodule.coe_zero,map_zero]

theorem combine_inj (w : ι → ℤ) (F : Seq) (n : ℤ) :
    Function.Injective (combine w F n) := by
  intro x y he
  funext i
  apply Subtype.ext
  rw [← combine_project x,← combine_project y,he]

lemma combine_single {i : ℕ} (x : part w F i (n+i)) :
    ∃ c : columns w F n, combine w F n c = x.val := by
  refine ⟨Pi.single (M:=fun j : ℕ => part w F j (n+j)) i x,?_⟩
  rw [combine_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,Submodule.coe_zero]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Pi.single_eq_same]
    exact (outside (.inr (by omega))).le x.property

lemma combine_mem (P : Submodule k (space F)) (h : ∀ i : ℕ, part w F i (n+i) ≤ P)
    (x : columns w F n) : combine w F n x ∈ P := by
  rw [combine_apply]
  exact Submodule.sum_mem _ (fun i _ => h i (x i).property)

section

def left (f : S × ℤ) (F : Seq) : space F →ₗ[k] space (f::F) :=
  LinearMap.inl k _ _

def right (f : S × ℤ) (F : Seq) : space F →ₗ[k] space (f::F) :=
  LinearMap.inr k _ _

lemma pair_mem {f : S × ℤ} {P : Submodule k (space (f::F))} {x y : space F}
    (hx : x ∈ P.comap (left f F)) (hy : y ∈ P.comap (right f F)) : (x,y) ∈ P := by
  have he : left f F x + right f F y = (x,y) :=
    Prod.ext (add_zero _) (zero_add _)
  rw [← he]
  exact Submodule.add_mem P hx hy

lemma row_span (w : ι → ℤ) (F : Seq) (i : ℤ) (P : Submodule k (space F))
    (h : ∀ n : ℤ, part w F i n ≤ P) : row F i ≤ P := by
  induction F generalizing i with
  | nil =>
    by_cases hi : i = 0
    · subst i
      intro x _
      change S at x
      rw [as_sum x]
      apply Submodule.sum_mem
      intro d _
      apply h (Finsupp.weight w d)
      erw [part,ite_eq_left (rfl : (0:ℤ)=0)]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
    erw [row,ite_eq_right hi]
    exact bot_le
  | cons f F ih =>
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := row_pair.mp hxy
    apply pair_mem
    · apply ih i _ _ hx
      intro m a ha
      exact h m (part_pair.mpr ⟨ha,Submodule.zero_mem _⟩)
    · apply ih (i-1) _ _ hy
      intro m b hb
      exact h (m+f.2) (part_pair.mpr ⟨Submodule.zero_mem _,by rwa [add_sub_cancel_right]⟩)

lemma rows_span (F : Seq) (P : Submodule k (space F))
    (h : ∀ i, row F i ≤ P) : P = ⊤ := by
  induction F with
  | nil =>
    apply top_unique
    have he := h 0
    erw [row,ite_eq_left (rfl : (0:ℤ)=0)] at he
    exact he
  | cons f F ih =>
    apply top_unique
    rintro ⟨x,y⟩ _
    apply pair_mem
    · rw [ih (P.comap (left f F)) (by
        intro i a ha
        exact h i (row_pair.mpr ⟨ha,Submodule.zero_mem _⟩))]
      exact Submodule.mem_top
    · rw [ih (P.comap (right f F)) (by
        intro i b hb
        exact h (i+1) (row_pair.mpr ⟨Submodule.zero_mem _,by rwa [add_sub_cancel_right]⟩))]
      exact Submodule.mem_top

theorem parts_span (w : ι → ℤ) (F : Seq) (P : Submodule k (space F))
    (h : ∀ (i : ℕ) (n : ℤ), part w F i n ≤ P) : P = ⊤ := by
  apply rows_span
  intro i
  rcases lt_or_ge i 0 with hi|hi
  · rw [row_outside (.inl hi)]
    exact bot_le
  apply row_span w
  intro n
  simpa only [Int.toNat_of_nonneg hi] using h i.toNat n

end
end Monodromy.Pure
