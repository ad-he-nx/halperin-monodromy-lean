module

public import ArbitraryMonodromy.FilteredStable

@[expose] public section

/-! First-quadrant convergence, via the map sending a surviving cycle to
the class of that cycle in the associated graded of total cohomology. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable {A : Filtered.{u,v} k} {r n p : ℤ} {i : Index}
    {T : ModuleCat.{v} k}

namespace Abutment
variable (W : A.Abutment (total i) T) (h : A.Bounded) (s : Stable r i)

def toClosed (h : A.Bounded) (s : Stable r i) : A.Z r i →ₗ[k] A.cycles (total i) :=
  (A.Z r i).subtype.codRestrict _ (fun x =>
    ⟨h.le_zero _ _ (memZ.mp x.property).1,((h.stable_cycles s _).mp x.property).2⟩)

def toLevel (h : A.Bounded) (s : Stable r i) : A.Z r i →ₗ[k] W.level i.1 :=
  (W.proj.comp (toClosed h s)).codRestrict _ (fun x =>
    W.mem_level.mpr ⟨toClosed h s x,(memZ.mp x.property).1,rfl⟩)

lemma toLevel_surj (h : A.Bounded) (s : Stable r i) :
    Function.Surjective (W.toLevel h s) := by
  intro x
  obtain ⟨y,hy,he⟩ := W.mem_level.mp x.property
  have hz : y.val ∈ A.Z r i := (h.stable_cycles s _).mpr ⟨hy,y.property.2⟩
  exact ⟨⟨y.val,hz⟩,Subtype.ext he⟩

lemma kernel (h : A.Bounded) (s : Stable r i) (x : A.Z r i) :
    W.quotient i.1 (W.toLevel h s x) = 0 ↔ x.val ∈ A.B r i := by
  rw [W.quotient_zero,h.stable_boundaries s]
  constructor
  · intro hm
    obtain ⟨y,hy,he⟩ := W.mem_level.mp hm
    have hz : W.proj (toClosed h s x - y) = 0 := by
      rw [map_sub,he]; exact sub_self _
    obtain ⟨z,hz,eq⟩ := (W.exact _).mp hz
    refine ⟨z,hz,?_⟩
    change A.d z = x.val - y.val at eq
    rwa [eq,sub_sub_cancel]
  · rintro ⟨z,hz,he⟩
    have hd : A.d z ∈ A.cycles (total i) :=
      ⟨shift_mem (A.differential hz) le_rfl (sub_add_cancel _ _),A.square _⟩
    let y : A.cycles (total i) := ⟨_,hd⟩
    have hy : W.proj y = 0 := (W.exact y).mpr ⟨z,hz,rfl⟩
    apply W.mem_level.mpr
    refine ⟨toClosed h s x - y,he,?_⟩
    rw [map_sub,hy,sub_zero]
    rfl

def descend (h : A.Bounded) (s : Stable r i) : A.E r i →ₗ[k] W.Gr i.1 :=
  (A.N r i).liftQ ((W.quotient i.1).comp (W.toLevel h s)) (fun x hx =>
    (W.kernel h s x).mpr hx)

def convergence (h : A.Bounded) (s : Stable r i) : A.E r i ≃ₗ[k] W.Gr i.1 :=
  LinearEquiv.ofBijective (W.descend h s) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := repr x
      exact (cl_zero y).mpr ((W.kernel h s y).mp hx)
    · intro x
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨z,rfl⟩ := W.toLevel_surj h s y
      exact ⟨A.cl r i z,rfl⟩)

lemma convergence_cl (h : A.Bounded) (s : Stable r i) (x : A.Z r i) :
    W.convergence h s (A.cl r i x) = W.quotient i.1 (W.toLevel h s x) := rfl

end Abutment
end Monodromy.Filtered
