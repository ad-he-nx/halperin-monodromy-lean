module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import ArbitraryMonodromy.FilteredSphere

@[expose] public section

/-! Collapsing the boundary of the unit cube. The resulting sphere is
the one-point compactification of the open cube. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open scoped unitInterval Topology

section Collapse

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (s : Set Y)
open Classical in
def collapse (y : Y) : OnePoint s :=
  if h : y ∈ s then OnePoint.some ⟨y,h⟩ else OnePoint.infty

omit [TopologicalSpace Y] [T2Space Y] in
lemma collapse_inside {y : Y} (h : y ∈ s) : collapse s y = OnePoint.some ⟨y,h⟩ :=
  dite_eq_left h

omit [TopologicalSpace Y] [T2Space Y] in
lemma collapse_outside {y : Y} (h : y ∉ s) : collapse s y = OnePoint.infty :=
  dite_eq_right h

omit [TopologicalSpace Y] [T2Space Y] in
lemma collapse_pre {u : Set (OnePoint s)} (h : OnePoint.infty ∉ u) :
    collapse s ⁻¹' u = Subtype.val '' (OnePoint.some ⁻¹' u : Set s) := by
  ext y
  constructor
  · intro hy
    change collapse s y ∈ u at hy
    by_cases e : y ∈ s
    · rw [collapse_inside s e] at hy
      exact ⟨⟨y,e⟩,hy,rfl⟩
    · rw [collapse_outside s e] at hy
      exact (h hy).elim
  · rintro ⟨⟨y,hy⟩,h,rfl⟩
    change collapse s y ∈ u
    rwa [collapse_inside s hy]

lemma collapse_continuous (hs : IsOpen s) : Continuous (collapse s) := by
  apply continuous_def.mpr
  intro u hu
  by_cases e : OnePoint.infty ∈ u
  · apply isClosed_compl_iff.mp
    rw [← Set.preimage_compl,collapse_pre s (Set.notMem_compl_iff.mpr e),Set.preimage_compl]
    exact (((OnePoint.isOpen_def.mp hu).1 e).image continuous_subtypeVal).isClosed
  · rw [collapse_pre s e]
    exact hs.isOpenMap_subtypeVal _ (OnePoint.isOpen_def.mp hu).2

end Collapse

abbrev Box (n : ℕ) := Fin (n+2) → I
abbrev core (n : ℕ) := (Cube.boundary (Fin (n+2)))ᶜ

lemma core_open (n : ℕ) : IsOpen (core n) := by
  have e : core n = ⋂ i : Fin (n+2), {y : Box n | y i ≠ 0 ∧ y i ≠ 1} := by
    ext y
    simp [core,Cube.boundary]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (isOpen_ne_fun (continuous_apply i) continuous_const).inter
    (isOpen_ne_fun (continuous_apply i) continuous_const)

abbrev Mid := ↥(Set.Ioo (-1:ℝ) 1)

def stretch (n : ℕ) : core n ≃ₜ (Fin (n+2) → Mid) where
  toFun x i := ⟨2*(x.val i:ℝ)-1,by
    have ha : x.val i ≠ 0 := fun h => x.property ⟨i,.inl h⟩
    have hb : x.val i ≠ 1 := fun h => x.property ⟨i,.inr h⟩
    have a : (0:ℝ) < x.val i := lt_of_le_of_ne (x.val i).property.1 (fun h => ha (Subtype.ext h.symm))
    have b : (x.val i:ℝ) < 1 := lt_of_le_of_ne (x.val i).property.2 (fun h => hb (Subtype.ext h))
    exact ⟨by linarith,by linarith⟩⟩
  invFun y := ⟨fun i => ⟨((y i:ℝ)+1)/2,by
    have h := (y i).property
    exact ⟨by linarith [h.1],by linarith [h.2]⟩⟩,by
    rintro ⟨i,h|h⟩
    · have h' : ((y i:ℝ)+1)/2 = 0 := congrArg Subtype.val h
      linarith [(y i).property.1]
    · have h' : ((y i:ℝ)+1)/2 = 1 := congrArg Subtype.val h
      linarith [(y i).property.2]⟩
  left_inv x := Subtype.ext (funext fun i => Subtype.ext (by
    change (2*(x.val i:ℝ)-1+1)/2 = _
    ring))
  right_inv y := funext fun i => Subtype.ext (by
    change 2*(((y i:ℝ)+1)/2)-1 = _
    ring)
  continuous_toFun := continuous_pi fun i => Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtypeVal.comp ((continuous_apply i).comp
      continuous_subtypeVal))).sub continuous_const) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk
    (((continuous_subtypeVal.comp (continuous_apply i)).add continuous_const).div_const _) _) _

abbrev S (n : ℕ) := Shell (EuclideanSpace ℝ (Fin (n+3)))

def compactify (n : ℕ) : OnePoint (core n) ≃ₜ S n :=
  let e : core n ≃ₜ (Fin (n+2) → ℝ) :=
    (stretch n).trans (Homeomorph.piCongrRight fun _ => (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)
  e.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp))

def pt (n : ℕ) : S n := compactify n OnePoint.infty

def quot (n : ℕ) : C(Box n,S n) := ⟨fun y => compactify n (collapse (core n) y),
  (compactify n).continuous.comp (collapse_continuous _ (core_open n))⟩

lemma quot_boundary (n : ℕ) (u : Box n) (hu : u ∈ Cube.boundary (Fin (n+2))) :
    quot n u = pt n := congrArg (compactify n) (collapse_outside _ (not_not.mpr hu))

lemma quot_surjective (n : ℕ) : Function.Surjective (quot n) := by
  intro p
  obtain ⟨z,rfl⟩ := (compactify n).surjective p
  induction z using OnePoint.rec with
  | infty => exact ⟨0,quot_boundary _ _ ⟨0,.inl rfl⟩⟩
  | coe z => exact ⟨z.val,congrArg (compactify n) (collapse_inside _ z.property)⟩

lemma quot_map (n : ℕ) : Topology.IsQuotientMap (quot n) :=
  .of_surjective_continuous (quot_surjective n) (quot n).continuous

lemma quot_eq {n : ℕ} {u v : Box n} (e : quot n u = quot n v) :
    u = v ∨ (u ∈ Cube.boundary (Fin (n+2)) ∧ v ∈ Cube.boundary (Fin (n+2))) := by
  have h : collapse (core n) u = collapse (core n) v := (compactify n).injective e
  by_cases hu : u ∈ core n
  · rw [collapse_inside _ hu] at h
    by_cases hv : v ∈ core n
    · rw [collapse_inside _ hv] at h
      exact .inl (congrArg Subtype.val (OnePoint.coe_injective h))
    · rw [collapse_outside _ hv] at h
      cases h
  · rw [collapse_outside _ hu] at h
    by_cases hv : v ∈ core n
    · rw [collapse_inside _ hv] at h
      cases h
    · exact .inr ⟨not_not.mp hu,not_not.mp hv⟩

end Monodromy.Singular.Sphere
