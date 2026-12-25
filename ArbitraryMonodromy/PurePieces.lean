module

public import ArbitraryMonodromy.PureEuler
public import ArbitraryMonodromy.SingularModel

@[expose] public section

/-! Assemble degreewise comparisons with a homogeneous quotient into a cohomology algebra presentation. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

variable {I : Ideal (MvPolynomial ι k)}

def pr (h : GradedIdeal w I) (i : ℤ) : (S ⧸ I) →ₗ[k] (S ⧸ I) :=
  (I.restrictScalars k).liftQ
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (component w i))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h hx i))

lemma pr_piece (h : GradedIdeal w I) (i : ℤ) {x : S ⧸ I} (hx : x ∈ piece w I n) :
    pr h i x = if i = n then x else 0 := by
  obtain ⟨f,hf,rfl⟩ := mem_piece.mp hx
  change Ideal.Quotient.mk I (weightedHomogeneousComponent w i f) = _
  split
  · next hi => rw [hi,hf.weightedHomogeneousComponent_same]
  · next hi => rw [hf.weightedHomogeneousComponent_ne _ hi,map_zero]

theorem internal (hw : ∀ i, 0 < w i) (h : GradedIdeal w I) :
    DirectSum.IsInternal (fun n : ℕ => piece w I n) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    have le : (⨆ j : ℕ, ⨆ _ : j ≠ i, piece w I j) ≤ LinearMap.ker (pr h i) := by
      refine iSup_le (fun j => iSup_le (fun hj => ?_))
      intro x hx
      rw [LinearMap.mem_ker,pr_piece h i hx,ite_eq_right (by omega)]
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have eq := LinearMap.mem_ker.mp (le hy)
    rwa [pr_piece h i hx,ite_eq_left rfl] at eq
  · apply top_unique
    rw [← pieces_span w I]
    apply iSup_le
    intro i
    cases i with
    | ofNat i => exact le_iSup (fun n : ℕ => piece w I n) i
    | negSucc i => rw [Hilbert.negative hw I (by omega)]; exact bot_le

open Singular Singular.Fib
variable {Y : Type v} [TopologicalSpace Y]

def byDegree (hw : ∀ i, 0 < w i) (h : GradedIdeal w I)
    (e : ∀ n : ℕ, H k Y n ≃ₗ[k] piece w I n) :
    Total k Y ≃ₗ[k] S ⧸ I :=
  (DirectSum.congrLinearEquiv e).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (internal hw h))

lemma byDegree_single (hw : ∀ i, 0 < w i) (h : GradedIdeal w I)
    (e : ∀ n : ℕ, H k Y n ≃ₗ[k] piece w I n) (n : ℕ) (x : H k Y n) :
    byDegree hw h e (single n x) = (e n x).val := by
  unfold byDegree
  rw [LinearEquiv.trans_apply]
  have H := DirectSum.lmap_lof (fun i => (e i).toLinearMap) n x
  exact (congrArg (DirectSum.coeLinearMap _) H).trans (DirectSum.coeLinearMap_of _ _ _)

def byCohomology (hw : ∀ i, 0 < w i) (h : GradedIdeal w I)
    (e : ∀ n : ℕ, H k Y n ≃ₗ[k] piece w I n)
    (mul : ∀ {i j : ℕ} (a : H k Y i) (b : H k Y j),
      (e (i+j) (cupH a b)).val = (e i a).val * (e j b).val) : Model k Y (S ⧸ I) where
  equiv := byDegree hw h e
  cup := by
    intro i j x y
    rw [byDegree_single,byDegree_single,byDegree_single,mul]

lemma byCohomology_grade (hw : ∀ i, 0 < w i) (h : GradedIdeal w I)
    (e : ∀ n : ℕ, H k Y n ≃ₗ[k] piece w I n)
    (mul : ∀ {i j : ℕ} (a : H k Y i) (b : H k Y j),
      (e (i+j) (cupH a b)).val = (e i a).val * (e j b).val) :
    (byCohomology hw h e mul).grade = piece w I := by
  funext n
  cases n with
  | negSucc n => exact (Hilbert.negative hw _ (by omega)).symm
  | ofNat n =>
    apply Submodule.ext
    intro x
    change x ∈ LinearMap.range ((byCohomology hw h e mul).embed n) ↔ _
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨a,rfl⟩
      change byDegree hw h e (single n a) ∈ _
      rw [byDegree_single]
      exact (e n a).property
    · intro hx
      obtain ⟨a,ha⟩ := (e n).surjective ⟨x,hx⟩
      exact ⟨a,(byDegree_single hw h e n a).trans (congrArg Subtype.val ha)⟩


end Monodromy.Pure
