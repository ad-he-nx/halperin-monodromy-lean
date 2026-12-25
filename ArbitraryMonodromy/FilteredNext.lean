module

public import ArbitraryMonodromy.FilteredClass

@[expose] public section

/-! Eᵣ₊₁ representatives map onto the cycles at Eᵣ, and their images
are boundaries exactly when the representatives are zero on Eᵣ₊₁. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable {A : Filtered.{u,v} k} {r : ℤ} {i j : Index}

lemma prev_rel (r : ℤ) (i : Index) : Rel r ((shape r).prev i) i := by
  let j : Index := i - (r,1-r)
  have he : Rel r j i := sub_add_cancel _ _
  rw [(shape r).prev_eq' he]
  exact he

lemma next_rel (r : ℤ) (i : Index) : Rel r i ((shape r).next i) := by
  let j : Index := i + (r,1-r)
  have he : Rel r i j := rfl
  rw [(shape r).next_eq' he]

lemma inclZ (A : Filtered.{u,v} k) (r : ℤ) (i : Index) : A.Z (r+1) i ≤ A.Z r i := by
  intro x hx
  obtain ⟨h,h'⟩ := memZ.mp hx
  exact memZ.mpr ⟨h,shift_mem h' (by omega) rfl⟩

def forgetZ (A : Filtered.{u,v} k) (r : ℤ) (i : Index) : A.Z (r+1) i →ₗ[k] A.E r i :=
  (A.cl r i).comp (Submodule.inclusion (A.inclZ r i))

lemma forgetZ_cl (x : A.Z (r+1) i) :
    A.forgetZ r i x = A.cl r i ⟨x.val,A.inclZ r i x.property⟩ := rfl

lemma forgetZ_cycle (h : Rel r i j) (x : A.Z (r+1) i) :
    A.δ h (A.forgetZ r i x) = 0 := by
  rw [forgetZ_cl,δ_cl,cl_zero]
  have hp := h.fst
  exact Submodule.mem_sup_left (shift_mem (memZ.mp x.property).2 (by omega) h.degree)

lemma lift_cycle (h : Rel r i j) (y : A.E r i) (hy : A.δ h y = 0) :
    ∃ x : A.Z (r+1) i, A.forgetZ r i x = y := by
  obtain ⟨z,rfl⟩ := repr y
  rw [δ_cl,cl_zero,memB] at hy
  obtain ⟨w,hw,e⟩ := hy
  have hp := h.fst
  have hn := h.degree
  have w' := shift_mem (q := i.1+1) (m := total i) hw (by omega) (by omega)
  have hz : z.val - w ∈ A.Z (r+1) i := by
    refine memZ.mpr ⟨Submodule.sub_mem _ (memZ.mp z.property).1 (A.mono (by omega) w'),?_⟩
    rw [map_sub]
    exact shift_mem e (by omega) (by omega)
  refine ⟨⟨_,hz⟩,?_⟩
  rw [forgetZ_cl,cl_eq]
  change z.val - w - z.val ∈ _
  rw [sub_right_comm,sub_self,zero_sub]
  exact Submodule.mem_sup_left (Submodule.neg_mem _ w')

lemma lift_boundary (h : Rel r i j) (x : A.Z (r+1) j) :
    (∃ z, A.δ h z = A.forgetZ r j x) ↔ x.val ∈ A.B (r+1) j := by
  have hp := h.fst
  have hn := h.degree
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := repr z
    rw [δ_cl,forgetZ_cl,cl_eq,memB] at hz
    obtain ⟨w,hw,e⟩ := hz
    change A.d y.val - x.val - A.d w ∈ _ at e
    have e' : x.val - A.d (y.val - w) ∈ A.F (j.1+1) (total j) := by
      rw [map_sub,← neg_sub,sub_right_comm]
      exact Submodule.neg_mem _ e
    exact memB.mpr ⟨_,Submodule.sub_mem _ (shift_mem (memZ.mp y.property).1 (by omega) (by omega))
      (shift_mem hw (by omega) rfl),e'⟩
  · intro hx
    obtain ⟨w,hw,e⟩ := memB.mp hx
    have hz : A.d w ∈ A.F j.1 (total j) := by
      have hh := Submodule.sub_mem _ (memZ.mp x.property).1 (A.mono (by omega) e)
      rwa [sub_sub_cancel] at hh
    have hw' : w ∈ A.Z r i := memZ.mpr
      ⟨shift_mem hw (by omega) (by omega),shift_mem hz (by omega) (by omega)⟩
    refine ⟨A.cl r i ⟨w,hw'⟩,?_⟩
    rw [δ_cl,forgetZ_cl,cl_eq]
    change A.d w - x.val ∈ _
    rw [← neg_sub]
    exact Submodule.mem_sup_left (Submodule.neg_mem _ e)

end Monodromy.Filtered
