module

public import ArbitraryMonodromy.SingularDiskRelative
public import ArbitraryMonodromy.FilteredGlue

@[expose] public section

/-! The finite-cube definition of a Serre fibration gives the relative
simplex lifting used to identify the fibre cohomology and the cohomology
of the simplicial lifts. -/

noncomputable section
namespace Monodromy.Singular.Fib.DiskLifting
open Slide Semi
open scoped unitInterval
universe v w
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {π : C(Y,X)} (h : DiskLifting π)

include h in
theorem serre : SerreLifting π where
  point := h.simplex 0
  fill n f g B hf hb hc hm := by
    obtain ⟨r,r₀,ri⟩ := glue f B hb hm
    have e (a : {a : Box (n+1) // boundary a}) : π (r a) = g a.val := by
      rcases a with ⟨⟨t,x⟩,ha⟩
      rcases boundary_cases _ ha with ht|⟨i,hi,y,hy⟩
      · change t = 0 at ht
        subst t
        rw [r₀]
        exact hf x
      · change x = δ n i y at hy
        subst x
        rw [ri i hi]
        exact hc i hi t y
    obtain ⟨F,proj,restrict⟩ := h.relative g r e
    refine ⟨F,fun x => ?_,fun t x => proj (t,x),fun i hi t x => ?_⟩
    · exact (restrict ⟨(0,x),Or.inl rfl⟩).trans (r₀ x _)
    · exact (restrict ⟨_,on_side i hi t x⟩).trans (ri i hi t x _)

end Monodromy.Singular.Fib.DiskLifting
