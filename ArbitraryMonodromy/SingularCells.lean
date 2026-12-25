module

public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

/-! A finite-cell construction criterion. An atlas of characteristic
maps may list an open cell more than once. We index the resulting CW
structure by the distinct open images, using a dimension function to
control the frontiers. -/

noncomputable section
namespace Monodromy.Singular
open Topology Set Metric Filter
variable {Y : Type} [TopologicalSpace Y]

structure Cells (Y : Type) [TopologicalSpace Y] where
  dim : Y → ℕ
  label : Type
  finite : Finite label
  degree : label → ℕ
  stratum : label → Set Y
  partition : ∀ i j x, x ∈ stratum i → x ∈ stratum j → stratum i = stratum j
  cover : ∀ x, ∃ i, x ∈ stratum i
  dimension : ∀ i x, x ∈ stratum i → dim x = degree i
  coord : ∀ i, C(Fin (degree i) → ℝ,Y)
  interior : ∀ i, coord i '' ball 0 1 = stratum i
  injective : ∀ i, InjOn (coord i) (ball 0 1)
  boundary : ∀ i x, x ∈ sphere 0 1 → dim (coord i x) < degree i

namespace Cells
variable (c : Cells Y)

abbrev Cell (n : ℕ) := {s : Set Y // ∃ i, c.degree i = n ∧ c.stratum i = s}

lemma finite_cell (n : ℕ) : Finite (c.Cell n) := by
  have := c.finite
  change Set.Finite {s : Set Y | ∃ i, c.degree i = n ∧ c.stratum i = s}
  apply (Set.finite_range c.stratum).subset
  rintro s ⟨i,_,e⟩
  exact ⟨i,e⟩

lemma bound : ∀ᶠ n : ℕ in atTop, IsEmpty (c.Cell n) := by
  have := c.finite
  obtain ⟨a,ha⟩ := (Set.finite_range c.degree).bddAbove
  filter_upwards [eventually_gt_atTop a] with n hn
  refine ⟨?_⟩
  rintro ⟨_,i,rfl,_⟩
  exact hn.not_ge (ha (Set.mem_range_self _))

lemma chart_exists (n : ℕ) (s : c.Cell n) :
    ∃ f : C(Fin n → ℝ,Y), f '' ball 0 1 = s.val ∧ InjOn f (ball 0 1) ∧
      ∀ x ∈ sphere 0 1, c.dim (f x) < n := by
  obtain ⟨s,i,rfl,rfl⟩ := s
  exact ⟨c.coord i,c.interior i,c.injective i,c.boundary i⟩

def chart (n : ℕ) (s : c.Cell n) := (c.chart_exists n s).choose

def cellMap (n : ℕ) (s : c.Cell n) :=
  Set.InjOn.toPartialEquiv (c.chart n s) (ball 0 1) (c.chart_exists n s).choose_spec.2.1

lemma image (n : ℕ) (s : c.Cell n) : c.cellMap n s '' ball 0 1 = s.val :=
  (c.chart_exists n s).choose_spec.1

lemma dim_cell (n : ℕ) (s : c.Cell n) (y : Y) (hy : y ∈ s.val) : c.dim y = n := by
  obtain ⟨s,i,rfl,rfl⟩ := s
  exact c.dimension i y hy

lemma on_sphere (n : ℕ) (s : c.Cell n) (x : Fin n → ℝ) (hx : x ∈ sphere 0 1) :
    c.dim (c.cellMap n s x) < n :=
  (c.chart_exists n s).choose_spec.2.2 x hx

lemma source (n : ℕ) (s : c.Cell n) : (c.cellMap n s).source = ball 0 1 := rfl
lemma target (n : ℕ) (s : c.Cell n) : (c.cellMap n s).target = s.val := c.image n s

lemma continuous (n : ℕ) (s : c.Cell n) : ContinuousOn (c.cellMap n s) (closedBall 0 1) :=
  (c.chart n s).continuous.continuousOn

lemma inverse [T2Space Y] (n : ℕ) (s : c.Cell n) :
    ContinuousOn (c.cellMap n s).symm (c.cellMap n s).target := by
  let f := c.cellMap n s
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro A hA
  have hc : IsClosed (f '' (closedBall 0 1 ∩ A)) :=
    (((isCompact_closedBall _ _).inter_right hA).image (c.chart n s).continuous).isClosed
  have he : f.target.domRestrict f.symm ⁻¹' A =
      (Subtype.val : f.target → Y) ⁻¹' (f '' (closedBall 0 1 ∩ A)) := by
    ext y
    constructor
    · intro hy
      exact ⟨f.symm y.val,⟨ball_subset_closedBall (f.map_target y.property),hy⟩,
        f.right_inv y.property⟩
    · rintro ⟨x,⟨hx,hxA⟩,e⟩
      change f.symm y.val ∈ A
      have ht : x ∈ ball 0 1 := by
        by_contra hb
        have h := c.on_sphere n s x (closedBall_sdiff_ball.subset ⟨hx,hb⟩)
        change c.dim (f x) < n at h
        have hy : y.val ∈ s.val := (c.target n s).subset y.property
        rw [e,c.dim_cell n s _ hy] at h
        exact h.false
      rwa [← e,f.left_inv ht]
  rw [he]
  exact hc.preimage continuous_subtypeVal

lemma disjoint :
    (univ : Set (Σ n, c.Cell n)).PairwiseDisjoint
      (fun p => c.cellMap p.1 p.2 '' ball 0 1) := by
  rintro ⟨n,s⟩ _ ⟨m,t⟩ _ h
  apply Set.disjoint_left.mpr
  intro y hy hz
  have hs : y ∈ s.val := (c.image n s).subset hy
  have ht : y ∈ t.val := (c.image m t).subset hz
  have he : n = m := (c.dim_cell n s _ hs).symm.trans (c.dim_cell m t _ ht)
  subst m
  apply h
  apply congrArg (Sigma.mk n)
  apply Subtype.ext
  obtain ⟨s,i,_,rfl⟩ := s
  obtain ⟨t,j,_,rfl⟩ := t
  exact c.partition i j y hs ht

lemma contains (y : Y) :
    ∃ j : c.Cell (c.dim y), y ∈ c.cellMap (c.dim y) j '' closedBall 0 1 := by
  obtain ⟨i,hi⟩ := c.cover y
  let s : c.Cell (c.dim y) := ⟨c.stratum i,i,(c.dimension i y hi).symm,rfl⟩
  exact ⟨s,image_mono ball_subset_closedBall ((c.image _ s).symm.subset hi)⟩

lemma mapsTo (n : ℕ) (s : c.Cell n) :
    MapsTo (c.cellMap n s) (sphere 0 1)
      (⋃ m < n, ⋃ j, c.cellMap m j '' closedBall 0 1) := by
  intro x hx
  obtain ⟨j,hj⟩ := c.contains (c.cellMap n s x)
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr
    ⟨c.on_sphere n s x hx,mem_iUnion.mpr ⟨j,hj⟩⟩⟩

lemma union : ⋃ n, ⋃ j, c.cellMap n j '' closedBall 0 1 = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨j,hj⟩ := c.contains y
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨j,hj⟩⟩

variable [T2Space Y]

@[instance_reducible]
def cw : CWComplex (univ : Set Y) :=
  CWComplex.mkFinite _ c.Cell c.cellMap c.bound c.finite_cell c.source
    c.continuous c.inverse c.disjoint c.mapsTo c.union

lemma finiteCW : letI := c.cw; CWComplex.Finite (univ : Set Y) :=
  CWComplex.finite_mkFinite _ c.Cell c.cellMap c.bound c.finite_cell c.source
    c.continuous c.inverse c.disjoint c.mapsTo c.union

end Cells
end Monodromy.Singular
