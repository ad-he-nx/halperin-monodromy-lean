module

public import ArbitraryMonodromy.FilteredSphereCover

@[expose] public section

/-! Ordinary singular cohomology over an arbitrary field of a
positive-dimensional sphere in a real inner product space. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open Module
universe u v
variable {k : Type u} [Field k]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Fib

lemma eucl_rank (n : ℕ) : finrank ℝ (Eucl n) = n := by
  rw [finrank_euclideanSpace,Fintype.card_fin]

lemma pole [FiniteDimensional ℝ E] (n : ℕ) (dim : finrank ℝ E = n+1) :
    Nonempty (Shell E) := by
  have : Nontrivial E := (finrank_pos_iff (R:=ℝ)).mp (dim.symm ▸ Nat.succ_pos n)
  exact (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

theorem zero (k : Type u) [Field k] :
    (∃ e : H k (sphere 0) 0 ≃ₗ[k] k × k, e (oneH k (sphere 0)) = (1,1)) ∧
    ∀ i : ℕ, Subsingleton (H k (sphere 0) (i+1)) := by
  let E := Eucl (0+1)
  have he : finrank ℝ E = 0+1 := eucl_rank _
  have : Fact (finrank ℝ E = 0+1) := ⟨he⟩
  obtain ⟨p⟩ := pole 0 he
  have := contractible 0 p
  have := contractible 0 (-p)
  have := empty_overlap p
  refine ⟨⟨MV.components (acyclic k p) (cover p),MV.components_one _ _⟩,fun i => ?_⟩
  exact ⟨fun a b => (MV.disjoint_positive (acyclic k p) a).trans
    (MV.disjoint_positive (acyclic k p) b).symm⟩

def Ranks (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ) : Prop :=
  Nonempty (H k X (n+1) ≃ₗ[k] k) ∧
    ∀ i : ℕ, i+1 ≠ n+1 → Subsingleton (H k X (i+1))

variable [FiniteDimensional ℝ E]

lemma rank_one (k : Type u) [Field k] (dim : finrank ℝ E = 0+2) :
    Ranks k (Shell E) 0 := by
  have : Fact (finrank ℝ E = 0+2) := ⟨dim⟩
  obtain ⟨p⟩ := pole 1 dim
  have := contractible 1 p
  have := contractible 1 (-p)
  obtain ⟨⟨e,he⟩,hz⟩ := zero k
  refine ⟨⟨MV.firstIso (acyclic k p) (equator 0 p) e he⟩,?_⟩
  rintro (_|i) hi
  · exact (hi rfl).elim
  · have := hz i
    exact (MV.suspensionEquiv (acyclic k p) (equator 0 p) i).surjective.subsingleton

lemma rank_step {n : ℕ} (dim : finrank ℝ E = n+1+2)
    (ih : Ranks k (sphere (n+1)) n) : Ranks k (Shell E) (n+1) := by
  have : Fact (finrank ℝ E = n+1+2) := ⟨dim⟩
  obtain ⟨p⟩ := pole (n+2) dim
  have := contractible (n+2) p
  have := contractible (n+2) (-p)
  have := sphere_connected n
  obtain ⟨⟨e⟩,hz⟩ := ih
  refine ⟨⟨(MV.suspensionEquiv (acyclic k p) (equator (n+1) p) n).symm.trans e⟩,?_⟩
  rintro (_|i) hi
  · exact MV.suspension_one (acyclic k p) (equator (n+1) p)
  · have := hz i (by omega)
    exact (MV.suspensionEquiv (acyclic k p) (equator (n+1) p) i).surjective.subsingleton

theorem standard (k : Type u) [Field k] (n : ℕ) : Ranks k (sphere (n+1)) n := by
  induction n with
  | zero => exact rank_one k (eucl_rank 2)
  | succ n ih => exact rank_step (eucl_rank (n+1+2)) ih

theorem ranks (k : Type u) [Field k] (n : ℕ) (dim : finrank ℝ E = n+2) :
    Ranks k (Shell E) n := by
  cases n with
  | zero => exact rank_one k dim
  | succ n => exact rank_step dim (standard k n)

def top (k : Type u) [Field k] (n : ℕ) (dim : finrank ℝ E = n+2) :
    H k (Shell E) (n+1) ≃ₗ[k] k := (ranks k n dim).1.some

theorem positive (k : Type u) [Field k] (n : ℕ) (dim : finrank ℝ E = n+2)
    (i : ℕ) (h : i+1 ≠ n+1) : Subsingleton (H k (Shell E) (i+1)) :=
  (ranks k n dim).2 i h

end Monodromy.Singular.Sphere
