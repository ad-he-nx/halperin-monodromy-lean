module

public import ArbitraryMonodromy.SingularZero
public import ArbitraryMonodromy.CoboundaryProduct
public import ArbitraryMonodromy.Descend

@[expose] public section

/-! Identification of H⁰ of singular cochains with global sections of
the local system, including for disconnected and empty bases. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {L : System k X}

lemma cocycle_zero_iff (x : (C 0).obj L) :
    (data k X).d 0 L x = 0 ↔ ∃ u : Global L, sectionC 0 u = x := by
  have e0 : SimplexData.omitAt 0 0 = vertex 1 := by
    apply OrderHom.ext
    funext i
    rw [show i = 0 by omega]
    rfl
  have e1 : SimplexData.omitAt 0 1 = vertex 0 := by
    apply OrderHom.ext
    funext i
    rw [show i = 0 by omega]
    rfl
  rw [← equal_faces_iff]
  have H := (data k X).d_apply 0 L x
  simp [Finset.sum_range_succ,e0,e1,← sub_eq_add_neg] at H
  exact (congrArg (· = 0) H).to_iff.trans sub_eq_zero

theorem section_bijective (L : System k X) :
    Function.Bijective ((data k X).cochains.sectionCycle (L := L)) := by
  constructor
  · intro u v huv
    exact section_injective L (congrArg Subtype.val huv)
  · intro x
    obtain ⟨u,hu⟩ := (cocycle_zero_iff (L := L) x.val).mp x.property
    exact ⟨u,Subtype.ext hu⟩

theorem H0_bijective (L : System k X) :
    Function.Bijective ((data k X).cochains.cohomology.cl (M := L)) :=
  (data k X).cochains.cl_bijective L (section_bijective L)

def H0_equiv (L : System k X) :
    Global L ≃ ((data k X).cochains.cohomology.H 0).obj L :=
  Equiv.ofBijective _ (H0_bijective L)

end Monodromy.Singular
