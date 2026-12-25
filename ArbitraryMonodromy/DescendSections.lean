module

public import ArbitraryMonodromy.SingularH0
public import ArbitraryMonodromy.SingularMap

@[expose] public section

/-! The global sections of a local system as a vector subspace,
linearly isomorphic to its degree-zero singular cohomology. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory Singular
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]

def sections (L : System k X) : Submodule k (∀ x, L.obj x) where
  carrier := {u | ∀ {x y} (f : x ⟶ y), (L.map f).hom (u x) = u y}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy a b f
    rw [Pi.add_apply,Pi.add_apply,map_add,hx f,hy f]
  smul_mem' := by
    intro c x hx a b f
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx f]

def sectionsEquiv (L : System k X) : sections L ≃ₗ[k] (D k X).Group 0 L where
  toEquiv := H0_equiv L
  map_add' x y := by
    change (D k X).toH 0 L _ = (D k X).toH 0 L ((D k X).sectionCycle x) +
      (D k X).toH 0 L ((D k X).sectionCycle y)
    rw [← map_add]
    rfl
  map_smul' c x := by
    change (D k X).toH 0 L _ = c • (D k X).toH 0 L ((D k X).sectionCycle x)
    rw [← map_smul]
    rfl

lemma sectionsEquiv_apply (L : System k X) (x : sections L) :
    sectionsEquiv L x = (D k X).sectionClass x := rfl

lemma sectionsEquiv_point (L : System k X) (z : (D k X).cycles 0 L) (x : X) :
    ((sectionsEquiv L).symm ((D k X).toH 0 L z)).val ⟨x⟩ = point z.val x := by
  let u := (sectionsEquiv L).symm ((D k X).toH 0 L z)
  have he : (D k X).sectionCycle u = z :=
    (D k X).zero_injective L ((sectionsEquiv L).apply_symm_apply _)
  exact congrArg (fun y : (D k X).cycles 0 L => point y.val x) he

end Monodromy.LocalSystems
