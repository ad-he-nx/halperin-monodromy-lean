module

public import ArbitraryMonodromy.SingularCells

@[expose] public section

/-! Transporting the characteristic maps by a homeomorphism preserves
the finite-cell presentation, including its dimension function. -/

noncomputable section
namespace Monodromy.Singular.Cells
open Topology Set Metric
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def transport (c : Cells Y) (e : Y ≃ₜ Z) : Cells Z where
  dim z := c.dim (e.symm z)
  label := c.label
  finite := c.finite
  degree := c.degree
  stratum i := e.symm ⁻¹' c.stratum i
  partition i j x hi hj := congrArg (fun s => e.symm ⁻¹' s) (c.partition i j (e.symm x) hi hj)
  cover z := c.cover (e.symm z)
  dimension i z h := c.dimension i (e.symm z) h
  coord i := e.toContinuousMap.comp (c.coord i)
  interior i := by
    change (e ∘ c.coord i) '' _ = _
    rw [Set.image_comp,c.interior]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact show e.symm (e y) ∈ c.stratum i by rwa [Homeomorph.symm_apply_apply]
    · intro hz
      exact ⟨e.symm z,hz,e.apply_symm_apply _⟩
  injective i _ hx _ hy h := c.injective i hx hy (e.injective h)
  boundary i x hx := by
    change c.dim (e.symm (e _)) < _
    rw [Homeomorph.symm_apply_apply]
    exact c.boundary i _ hx

end Monodromy.Singular.Cells
