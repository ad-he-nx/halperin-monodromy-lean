module

public import ArbitraryMonodromy.FilteredFormsProduct
public import ArbitraryMonodromy.FilteredDiagramHomotopy

@[expose] public section

/-! Natural chain maps induce maps on compatible assignments,
and pointwise natural homotopies identify the induced maps on
cohomology. Consequently contractible, extendable diagrams compute
canonically isomorphic cohomology groups. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Type} [TopologicalSpace X]

namespace Map
variable (F : Map A B) (X : Type) [TopologicalSpace X]

def onForms (n : ℕ) : A.forms X n →ₗ[k] B.forms X n where
  toFun x := ⟨fun p s => F.app p n (x.val p s),by
    unfold forms
    intro p q f s
    rw [F.natural,x.property f]⟩
  map_add' x y := Subtype.ext (funext fun p => funext fun s => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun p => funext fun s => map_smul _ _ _)

def onSections (n : ℕ) : A.sections X n →ₗ[k] B.sections X n := F.onForms X n

lemma onSections_d (n : ℕ) (x : A.sections X n) :
    F.onSections X (n+1) (A.secD X n x) = B.secD X n (F.onSections X n x) :=
  Subtype.ext (funext fun p => funext fun s => (F.valid p).chain n (x.val p s))

def onCycles (n : ℕ) : A.Z X n →ₗ[k] B.Z X n :=
  ((F.onSections X n).comp (A.Z X n).subtype).codRestrict _ (by
    intro z
    change B.secD X n (F.onSections X n z.val) = 0
    rw [← F.onSections_d,show A.secD X n z.val = 0 from z.property,map_zero])

lemma onCycles_apply (z : A.Z X n) (p : ℕ) (s : Simplex X p) :
    (F.onCycles X n z).val.val p s = F.app p n (z.val.val p s) := rfl

lemma sends_boundary (n : ℕ) :
    A.boundaries X n ≤ (B.boundaries X n).comap (F.onCycles X n) := by
  cases n with
  | zero => rw [boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨F.onSections X n y,Subtype.ext (F.onSections_d X n y).symm⟩

def hom (n : ℕ) : A.H X n →ₗ[k] B.H X n :=
  (A.boundaries X n).mapQ (B.boundaries X n) (F.onCycles X n) (F.sends_boundary X n)

lemma hom_toH (z : A.Z X n) :
    F.hom X n (A.toH X n z) = B.toH X n (F.onCycles X n z) := rfl

lemma hom_id (z : A.H X n) : (id A).hom X n z = z := by
  obtain ⟨z,rfl⟩ := A.onto X n z
  rfl

lemma hom_comp {C : Diagram k} (G : Map B C) (z : A.H X n) :
    (G.comp F).hom X n z = G.hom X n (F.hom X n z) := by
  obtain ⟨z,rfl⟩ := A.onto X n z
  rfl

end Map

namespace Homotopy
variable {F G : Map A B} (h : Homotopy F G) (X : Type) [TopologicalSpace X]

def primitive (z : A.Z X (n+1)) : B.forms X n :=
  ⟨fun p s => h.app p n (z.val.val p s),by
    unfold forms
    intro p q f s
    rw [h.natural,z.val.property f]⟩

include h in
lemma eq_zero (z : A.Z X 0) : F.onCycles X 0 z = G.onCycles X 0 z := by
  apply Subtype.ext
  apply Subtype.ext
  funext p s
  apply sub_eq_zero.mp
  rw [F.onCycles_apply,G.onCycles_apply,h.valid,boundary_zero,A.closed_at X,map_zero]

lemma eq_succ (z : A.Z X (n+1)) :
    B.D X n (h.primitive X z) = (F.onCycles X (n+1) z - G.onCycles X (n+1) z).val := by
  apply Subtype.ext
  funext p s
  change B.d p n (h.app p n (z.val.val p s)) =
    F.app p (n+1) (z.val.val p s) - G.app p (n+1) (z.val.val p s)
  rw [h.valid,boundary_succ,A.closed_at X,map_zero,add_zero]

include h in
theorem hom_eq (n : ℕ) : F.hom X n = G.hom X n := by
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := A.onto X n z
  rw [F.hom_toH,G.hom_toH]
  cases n with
  | zero => rw [h.eq_zero X z]
  | succ n =>
    rw [← sub_eq_zero,← map_sub,B.zero_iff X]
    exact ⟨h.primitive X z,h.eq_succ X z⟩

end Homotopy

section
variable (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p) (b : Extend B)
    (X : Type) [TopologicalSpace X]

def equivalence (n : ℕ) : A.H X n ≃ₗ[k] B.H X n :=
  LinearEquiv.ofLinearMap (comparison C b |>.hom X n) (comparison D a |>.hom X n)
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,← Map.hom_comp,
        (homotopy _ (Map.id B) D b).hom_eq X n,Map.hom_id,LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,← Map.hom_comp,
        (homotopy _ (Map.id A) C a).hom_eq X n,Map.hom_id,LinearMap.id_apply])

lemma equivalence_apply (F : Map A B) (z : A.H X n) :
    equivalence C a D b X n z = F.hom X n z :=
  DFunLike.congr_fun ((homotopy (comparison C b) F C b).hom_eq X n) z

end
end Diagram
end Monodromy.PL
