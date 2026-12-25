module

public import ArbitraryMonodromy.FilteredNext

@[expose] public section

/-! The canonical successive-page isomorphisms and the cohomological
spectral sequence of a decreasingly filtered cochain complex. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable (A : Filtered.{u,v} k) (r : ℤ) (i : Index)
abbrev sc := (A.page r).sc i

lemma sc_in (x : A.E r ((shape r).prev i)) : (A.sc r i).f.hom x = A.δ (prev_rel r i) x := by
  change (A.arrow r _ _).hom x = _
  rw [A.arrow_eq (prev_rel r i)]
  rfl

lemma sc_out (x : A.E r i) : (A.sc r i).g.hom x = A.δ (next_rel r i) x := by
  change (A.arrow r _ _).hom x = _
  rw [A.arrow_eq (next_rel r i)]
  rfl

lemma sc_cycle (x : A.Z (r+1) i) : (A.sc r i).g.hom (A.forgetZ r i x) = 0 := by
  exact (A.sc_out r i _).trans (forgetZ_cycle _ x)

def transition : A.Z (r+1) i →ₗ[k] (A.sc r i).homology :=
  project (A.sc r i) (A.forgetZ r i) (A.sc_cycle r i)

lemma transition_kernel (x : A.Z (r+1) i) :
    A.transition r i x = 0 ↔ x.val ∈ A.B (r+1) i := by
  refine (project_zero (A.sc r i) (A.forgetZ r i) (A.sc_cycle r i) x).trans ?_
  refine Iff.trans ?_ (lift_boundary (prev_rel r i) x)
  exact exists_congr fun z => eq_comm.trans ((congrArg (fun y => A.forgetZ r i x = y)
    (A.sc_in r i z)).to_iff.trans eq_comm)

lemma transition_surj : Function.Surjective (A.transition r i) := by
  apply project_surj
  intro y hy
  exact lift_cycle (A := A) (next_rel r i) y ((A.sc_out r i y).symm.trans hy)

def compare : A.E (r+1) i →ₗ[k] (A.sc r i).homology :=
  (A.N (r+1) i).liftQ (A.transition r i) (fun x hx => (A.transition_kernel r i x).mpr hx)

lemma compare_cl (x : A.Z (r+1) i) : A.compare r i (A.cl (r+1) i x) = A.transition r i x := rfl

lemma compare_bijective : Function.Bijective (A.compare r i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨y,rfl⟩ := repr x
    exact (cl_zero y).mpr ((A.transition_kernel r i y).mp h)
  · intro y
    obtain ⟨x,hx⟩ := A.transition_surj r i y
    exact ⟨A.cl (r+1) i x,hx⟩

def iso : (A.page r).homology i ≅ (A.page (r+1)).X i :=
  (LinearEquiv.ofBijective (A.compare r i) (A.compare_bijective r i)).toModuleIso.symm

lemma iso_inv_cl (x : A.Z (r+1) i) :
    (A.iso r i).inv.hom (A.cl (r+1) i x) = A.transition r i x := rfl

/-- All pages arise from the filtration, with an arbitrary first index.
For r₀ = 2 this is the category used by the local-system arguments. -/
def sequence (r₀ : ℤ := 2) : CohomologicalSpectralSequence (ModuleCat.{v} k) r₀ where
  page r _ := A.page r
  iso r r' i eq _ := by subst r'; exact A.iso r i

end Monodromy.Filtered
