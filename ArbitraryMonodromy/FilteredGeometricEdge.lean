module

public import ArbitraryMonodromy.FilteredEdgeCollapse
public import ArbitraryMonodromy.DescendColumn

@[expose] public section

/-! The geometric edge in arbitrary degrees and with arbitrary
coefficients. The simultaneous restrictions of a global class
constitute a section. Under collapse every section lifts. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (L : System k X) (b : X)

def atBase : sections L →ₗ[k] L.obj ⟨b⟩ :=
  (LinearMap.proj (FundamentalGroupoid.mk b)).comp (sections L).subtype

def fixed (x : L.obj ⟨b⟩) : Prop :=
  ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b, (L.map g).hom x = x

lemma atBase_fixed (x : sections L) : fixed L b (atBase L b x) :=
  fun g => x.property g

variable [PathConnectedSpace X]

lemma atBase_injective : Function.Injective (atBase L b) := by
  intro x y he
  apply Subtype.ext
  funext z
  exact (x.property (path b z).hom).symm.trans
    ((congrArg (L.map (path b z).hom).hom he).trans (y.property (path b z).hom))

theorem atBase_range (x : L.obj ⟨b⟩) : x ∈ LinearMap.range (atBase L b) ↔ fixed L b x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact atBase_fixed _ _ y
  · intro hx
    let y := fun z => (L.map (path b z).hom).hom x
    have hy : y ∈ sections L := by
      intro z w f
      have hh := congrArg (L.map (path b w).hom).hom
        (hx ((path b z).hom ≫ f ≫ (path b w).inv))
      rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,
        Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,L.map_comp,
        ModuleCat.hom_comp] at hh
      exact hh
    exact ⟨⟨y,hy⟩,hx (path b ⟨b⟩).hom⟩

end Monodromy.LocalSystems
end

noncomputable section
namespace Monodromy.Singular.Lift.Calculation
open LocalSystems CategoryTheory Vertical
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {A : FundamentalGroupoid X → Type u}
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] (C : Calculation k π A)
    [∀ x, FiniteDimensional k (A x)]

def atFibre (L : System k X) (n : ℕ) (b : X) :
    (complex k π L).E 2 (ind n) →ₗ[k] (C.F.row L n).obj ⟨b⟩ :=
  (atBase _ b).comp (C.column L n).toLinearMap

lemma atFibre_apply (L : System k X) (n : ℕ) (b : X) (z : (complex k π L).E 2 (ind n)) :
    C.atFibre L n b z = C.B.atPoint C.h L n b (embed π (r := 2) (by decide) L n z b) :=
  C.column_point L n z b

theorem section_lifts (collapse : Pages.Collapse (sequence k π).obj)
    (L : System k X) (n : ℕ) (z : sections (C.F.row L n)) :
    ∃ w : GlobalH π L n, ∀ b : X, trivialH π L n b (restriction π L n w b) =
      C.B.rowEquiv C.h L n ⟨b⟩ (z.val ⟨b⟩) := by
  obtain ⟨a,rfl⟩ := (C.column L n).surjective z
  obtain ⟨w,hw⟩ := (edge_of_collapse π collapse L n).ge (LinearMap.mem_range_self _ a)
  exact ⟨w,fun b => (congrArg (trivialH π L n b) (congrFun hw b)).trans
    (C.column_restrict L n a b).symm⟩

theorem section_of_global (L : System k X) (n : ℕ) (w : GlobalH π L n) :
    ∃ z : sections (C.F.row L n), ∀ b : X, trivialH π L n b (restriction π L n w b) =
      C.B.rowEquiv C.h L n ⟨b⟩ (z.val ⟨b⟩) := by
  obtain ⟨a,ha⟩ := restrict_le π (r := 2) (by decide) L n (LinearMap.mem_range_self _ w)
  exact ⟨C.column L n a,fun b => (congrArg (trivialH π L n b) (congrFun ha b).symm).trans
    (C.column_restrict L n a b).symm⟩

variable [PathConnectedSpace X]

lemma atFibre_injective (L : System k X) (n : ℕ) (b : X) :
    Function.Injective (C.atFibre L n b) :=
  (atBase_injective _ _).comp (C.column _ _).injective

theorem atFibre_range (L : System k X) (n : ℕ) (b : X) (x : (C.F.row L n).obj ⟨b⟩) :
    x ∈ LinearMap.range (C.atFibre L n b) ↔ fixed (C.F.row L n) b x := by
  rw [← atBase_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨C.column L n a,ha⟩,fun ⟨a,ha⟩ =>
    ⟨(C.column L n).symm a,(congrArg (atBase _ b) ((C.column L n).apply_symm_apply a)).trans ha⟩⟩

/-- At one fibre the image is exactly the invariants of its tensor row. -/
theorem invariant_cycles (collapse : Pages.Collapse (sequence k π).obj)
    (L : System k X) (n : ℕ) (b : X) (x : (C.F.row L n).obj ⟨b⟩) :
    (∃ w : GlobalH π L n, trivialH π L n b (preH (inc π b) ((pullback π).obj L) n w) =
      C.B.rowEquiv C.h L n ⟨b⟩ x) ↔ fixed (C.F.row L n) b x := by
  rw [← atBase_range]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z,hz⟩ := C.section_of_global L n w
    exact ⟨z,(C.B.rowEquiv C.h L n ⟨b⟩).injective ((hz b).symm.trans hw)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := C.section_lifts collapse L n z
    exact ⟨w,hw b⟩

end Monodromy.Singular.Lift.Calculation
