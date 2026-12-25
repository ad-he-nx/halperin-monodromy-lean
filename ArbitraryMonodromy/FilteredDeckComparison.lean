module

public import ArbitraryMonodromy.FilteredDeckSections
public import ArbitraryMonodromy.FilteredComparisonCup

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
variable {X : Shape}

namespace Map
variable (F : Map A B) (X : Shape)

def deckOnForms (n : ℕ) : A.deckForms X n →ₗ[k] B.deckForms X n where
  toFun x := ⟨fun p s => F.app p n (x.val p s),by
    unfold deckForms
    intro p q f s
    rw [F.natural,x.property f]⟩
  map_add' x y := Subtype.ext (funext fun p => funext fun s => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun p => funext fun s => map_smul _ _ _)

def deckOnSections (n : ℕ) : A.deckSections X n →ₗ[k] B.deckSections X n := F.deckOnForms X n

lemma deckOnSections_d (n : ℕ) (x : A.deckSections X n) :
    F.deckOnSections X (n+1) (A.deckSecD X n x) = B.deckSecD X n (F.deckOnSections X n x) :=
  Subtype.ext (funext fun p => funext fun s => (F.valid p).chain n (x.val p s))

def deckOnCycles (n : ℕ) : A.deckZ X n →ₗ[k] B.deckZ X n :=
  ((F.deckOnSections X n).comp (A.deckZ X n).subtype).codRestrict _ (by
    intro z
    change B.deckSecD X n (F.deckOnSections X n z.val) = 0
    rw [← F.deckOnSections_d,show A.deckSecD X n z.val = 0 from z.property,map_zero])

lemma deckOnCycles_apply (z : A.deckZ X n) (p : ℕ) (s : X.obj p) :
    (F.deckOnCycles X n z).val.val p s = F.app p n (z.val.val p s) := rfl

lemma deckSends_boundary (n : ℕ) :
    A.deckBoundaries X n ≤ (B.deckBoundaries X n).comap (F.deckOnCycles X n) := by
  cases n with
  | zero => rw [deckBoundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨F.deckOnSections X n y,Subtype.ext (F.deckOnSections_d X n y).symm⟩

def deckHom (n : ℕ) : A.deckH X n →ₗ[k] B.deckH X n :=
  (A.deckBoundaries X n).mapQ (B.deckBoundaries X n) (F.deckOnCycles X n) (F.deckSends_boundary X n)

lemma deckHom_toH (z : A.deckZ X n) :
    F.deckHom X n (A.deckToH X n z) = B.deckToH X n (F.deckOnCycles X n z) := rfl

lemma deckHom_id (z : A.deckH X n) : (id A).deckHom X n z = z := by
  obtain ⟨z,rfl⟩ := A.deckOnto X n z
  rfl

lemma deckHom_comp {C : Diagram k} (G : Map B C) (z : A.deckH X n) :
    (G.comp F).deckHom X n z = G.deckHom X n (F.deckHom X n z) := by
  obtain ⟨z,rfl⟩ := A.deckOnto X n z
  rfl

end Map

namespace Homotopy
variable {F G : Map A B} (h : Homotopy F G) (X : Shape)

def deckPrimitive (z : A.deckZ X (n+1)) : B.deckForms X n :=
  ⟨fun p s => h.app p n (z.val.val p s),by
    unfold deckForms
    intro p q f s
    rw [h.natural,z.val.property f]⟩

include h in
lemma deckEq_zero (z : A.deckZ X 0) : F.deckOnCycles X 0 z = G.deckOnCycles X 0 z := by
  apply Subtype.ext
  apply Subtype.ext
  funext p s
  apply sub_eq_zero.mp
  rw [F.deckOnCycles_apply,G.deckOnCycles_apply,h.valid,boundary_zero,A.deckClosed_at X,map_zero]

lemma deckEq_succ (z : A.deckZ X (n+1)) :
    B.deckD X n (h.deckPrimitive X z) = (F.deckOnCycles X (n+1) z - G.deckOnCycles X (n+1) z).val := by
  apply Subtype.ext
  funext p s
  change B.d p n (h.app p n (z.val.val p s)) =
    F.app p (n+1) (z.val.val p s) - G.app p (n+1) (z.val.val p s)
  rw [h.valid,boundary_succ,A.deckClosed_at X,map_zero,add_zero]

include h in
theorem deckHom_eq (n : ℕ) : F.deckHom X n = G.deckHom X n := by
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := A.deckOnto X n z
  rw [F.deckHom_toH,G.deckHom_toH]
  cases n with
  | zero => rw [h.deckEq_zero X z]
  | succ n =>
    rw [← sub_eq_zero,← map_sub,B.deckZero_iff X]
    exact ⟨h.deckPrimitive X z,h.deckEq_succ X z⟩

end Homotopy

section
variable (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p) (b : Extend B)
    (X : Shape)

def deckEquivalence (n : ℕ) : A.deckH X n ≃ₗ[k] B.deckH X n :=
  LinearEquiv.ofLinearMap (comparison C b |>.deckHom X n) (comparison D a |>.deckHom X n)
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,← Map.deckHom_comp,
        (homotopy _ (Map.id B) D b).deckHom_eq X n,Map.deckHom_id,LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,← Map.deckHom_comp,
        (homotopy _ (Map.id A) C a).deckHom_eq X n,Map.deckHom_id,LinearMap.id_apply])

lemma deckEquivalence_apply (F : Map A B) (z : A.deckH X n) :
    deckEquivalence C a D b X n z = F.deckHom X n z :=
  DFunLike.congr_fun ((homotopy (comparison C b) F C b).deckHom_eq X n) z

end

namespace Map
variable (F : Map A B) (P : Product A) (Q : Product B)
variable (X : Shape)

def deckProductPrimitive (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n+1) (x : A.deckZ X i) (y : A.deckZ X j) : B.deckForms X n :=
  ⟨fun p s => T.app p i j n e (x.val.val p s) (y.val.val p s),by
    unfold deckForms
    intro p q f s
    rw [T.natural,x.val.property f,y.val.property f]⟩

lemma deckProductDifference (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n) (x : A.deckZ X i) (y : A.deckZ X j) (p : ℕ) (s : X.obj p) :
    (F.deckOnCycles X n (P.deckCycles X i j n e x y) -
      Q.deckCycles X i j n e (F.deckOnCycles X i x) (F.deckOnCycles X j y)).val.val p s =
      Tensor.post (T.app p) i j n e (x.val.val p s) (y.val.val p s) := by
  have he := T.valid p i j n e (x.val.val p s) (y.val.val p s)
  rw [Tensor.boundary_apply,A.deckClosed_at X,A.deckClosed_at X,LinearMap.map_zero₂,
    map_zero,smul_zero,add_zero,add_zero] at he
  exact he

lemma deckHom_product (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n) (x : A.deckZ X i) (y : A.deckZ X j) :
    F.deckHom X n (A.deckToH X n (P.deckCycles X i j n e x y)) =
      B.deckToH X n (Q.deckCycles X i j n e (F.deckOnCycles X i x) (F.deckOnCycles X j y)) := by
  rw [F.deckHom_toH,← sub_eq_zero,← map_sub]
  cases n with
  | zero =>
    have he : F.deckOnCycles X 0 (P.deckCycles X i j 0 e x y) -
        Q.deckCycles X i j 0 e (F.deckOnCycles X i x) (F.deckOnCycles X j y) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext p s
      exact F.deckProductDifference P Q X T e x y p s
    rw [he,map_zero]
  | succ n =>
    rw [B.deckZero_iff X]
    refine ⟨F.deckProductPrimitive P Q X T e x y,Subtype.ext (funext fun p => funext fun s => ?_)⟩
    exact (F.deckProductDifference P Q X T e x y p s).symm

theorem deckHom_cup (C : ∀ p, Contract A p) (b : Extend B) (x : A.deckH X i) (y : A.deckH X j) :
    F.deckHom X (i+j) (P.deckCup X i j x y) = Q.deckCup X i j (F.deckHom X i x) (F.deckHom X j y) := by
  obtain ⟨x,rfl⟩ := A.deckOnto X i x
  obtain ⟨y,rfl⟩ := A.deckOnto X j y
  exact F.deckHom_product P Q X (Tensor.homotopy _ _ C C b) rfl x y

end Map

theorem deckEquivalence_cup (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p)
    (b : Extend B) (X : Shape) (P : Product A) (Q : Product B)
    (x : A.deckH X i) (y : A.deckH X j) :
    deckEquivalence C a D b X (i+j) (P.deckCup X i j x y) =
      Q.deckCup X i j (deckEquivalence C a D b X i x) (deckEquivalence C a D b X j y) :=
  (comparison C b).deckHom_cup P Q X C b x y

end Diagram
end Monodromy.PL

