module

public import ArbitraryMonodromy.DescendMesh

@[expose] public section

/-! Lebesgue numbers for pulling a two-set open cover back to a simplex. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {X : Type v} [TopologicalSpace X] {n m : ℕ} {U V : Set X}

def Small (U V : Set X) (σ : Simplex X m) : Prop :=
  Set.range σ ⊆ U ∨ Set.range σ ⊆ V

lemma Small.comp {σ : Simplex X m} (h : Small U V σ) (f : C(Delta n,Delta m)) :
    Small U V (σ.comp f) := by
  have he : Set.range (σ.comp f) ⊆ Set.range σ := by
    rintro _ ⟨p,rfl⟩
    exact ⟨f p,rfl⟩
  exact h.imp he.trans he.trans

theorem lebesgue (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = Set.univ)
    (σ : Simplex X m) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} (v : Vert (Delta m) n), Thin v r →
      Small U V (σ.comp (affine v)) := by
  let e : Delta m → Fin (m+1) → ℝ := fun p => p.weights
  have he : Topology.IsEmbedding e := StdSimplex.isEmbedding_toFun_comp_weights _ _
  obtain ⟨A,hA,hU⟩ := he.isInducing.isOpen_iff.mp (hu.preimage σ.continuous)
  obtain ⟨B,hB,hV⟩ := he.isInducing.isOpen_iff.mp (hv.preimage σ.continuous)
  let c : Bool → Set (Fin (m+1) → ℝ) := fun b => if b then A else B
  have hc : ∀ b, IsOpen (c b) := by
    rintro (_|_)
    · exact hB
    · exact hA
  have hh : Set.range e ⊆ ⋃ b, c b := by
    rintro _ ⟨p,rfl⟩
    rcases (show σ p ∈ U ∪ V by rw [cover]; trivial) with h|h
    · refine Set.mem_iUnion.mpr ⟨true,?_⟩
      change p ∈ e ⁻¹' A
      rwa [hU]
    · refine Set.mem_iUnion.mpr ⟨false,?_⟩
      change p ∈ e ⁻¹' B
      rwa [hV]
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range he.continuous) hc hh
  refine ⟨r/2,by positivity,?_⟩
  intro n v hthin
  let a := affine v (first n)
  obtain ⟨b,hb⟩ := h (e a) ⟨a,rfl⟩
  have all (p : Delta n) : e (affine v p) ∈ c b := by
    apply hb
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hthin.affine_close p (first n) i) (half_lt_self hr)
  cases b
  · right
    rintro _ ⟨p,rfl⟩
    change affine v p ∈ σ ⁻¹' V
    rw [← hV]
    exact all p
  · left
    rintro _ ⟨p,rfl⟩
    change affine v p ∈ σ ⁻¹' U
    rw [← hU]
    exact all p

end Monodromy.Singular.Subdivision
