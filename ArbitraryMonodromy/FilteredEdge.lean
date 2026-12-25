module

public import ArbitraryMonodromy.FilteredFibreClasses

@[expose] public section

/-! The vertical edge theorem. At every page the classes of restrictions
of global cohomology are present. In the stable range these are all the
classes in column zero. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}


abbrev GlobalH (L : System k X) (n : ℕ) := (D k Y).Group n ((pullback π).obj L)

def restriction (L : System k X) (n : ℕ) :
    GlobalH π L n →ₗ[k] Fibres π L n :=
  LinearMap.pi fun x => preH (inc π x) ((pullback π).obj L) n

theorem restrict_le (hr : 1 ≤ r) (L : System k X) (n : ℕ) :
    LinearMap.range (restriction π L n) ≤ LinearMap.range (embed π hr L n) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨z,rfl⟩ := (D k Y).onto n ((pullback π).obj L) w
  let A := complex k π L
  let a := (totalCochains k π).pack L n z.val
  have hd : A.d a = 0 := by
    refine ((totalCochains k π).diff_pack n z.val).trans ?_
    have eq : (totalCochains k π).d n L z.val = 0 := z.property
    exact (congrArg ((totalCochains k π).pack L (n+1)) eq).trans (map_zero _)
  have ha : a ∈ A.Z r (ind n) := memZ.mpr
    ⟨shift_mem (homogeneous π (L := L) z.val) le_rfl (by simp [total]),by
      rw [hd]; exact Submodule.zero_mem _⟩
  refine ⟨A.cl r (ind n) ⟨a,ha⟩,funext fun x => ?_⟩
  apply congrArg ((D k _).toH n (coeff π L x))
  exact Subtype.ext (congrArg (restricted π L n x) ((totalCochains k π).pack_same n z.val))

theorem edge (hr : 1 ≤ r) (L : System k X) (n : ℕ) (s : (n : ℤ)+1 < r) :
    LinearMap.range (embed π hr L n) = LinearMap.range (restriction π L n) := by
  apply le_antisymm _ (restrict_le π hr L n)
  rintro _ ⟨w,rfl⟩
  obtain ⟨z,rfl⟩ := Filtered.repr w
  have closed := (((bounded k π L).stable_cycles
    (show Stable r (ind n) from ⟨hr,s⟩) _).mp z.property).2
  let c : (D k Y).cycles n ((pullback π).obj L) :=
    ⟨z.val n,congrFun closed (n+1)⟩
  exact ⟨(D k Y).toH _ _ c,rfl⟩

theorem antitone {s : ℤ} (hr : 1 ≤ r) (hs : 1 ≤ s) (h : r ≤ s)
    (L : System k X) (n : ℕ) :
    LinearMap.range (embed π hs L n) ≤ LinearMap.range (embed π hr L n) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨z,rfl⟩ := Filtered.repr w
  obtain ⟨hz,hd⟩ := memZ.mp z.property
  have ha : z.val ∈ (complex k π L).Z r (ind n) := memZ.mpr
    ⟨hz,shift_mem hd (add_le_add_right h _) rfl⟩
  exact ⟨(complex k π L).cl _ _ ⟨_,ha⟩,rfl⟩

end Monodromy.Singular.Vertical
