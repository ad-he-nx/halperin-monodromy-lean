module

public import ArbitraryMonodromy.FilteredTensorHomotopy
public import ArbitraryMonodromy.FilteredComparison

@[expose] public section

/-! Any comparison of extendable acyclic models preserves multiplication
on cohomology. The products need only respect units, faces and the
cochain Leibniz rule. No commutativity on cochains is required. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Type} [TopologicalSpace X]

lemma Product.leibniz_degree (P : Product A) (p : ℕ) (e : i+j=n) (x : A.obj p i)
    (y : A.obj p j) :
    A.d p n (P.mul p i j n e x y) =
      P.mul p (i+1) j (n+1) (by omega) (A.d p i x) y +
        (-1:k)^i • P.mul p i (j+1) (n+1) (by omega) x (A.d p j y) := by
  subst n
  exact P.leibniz _ _ _ _ _

namespace Map
variable (F : Map A B) (P : Product A) (Q : Product B)

def afterProduct : Tensor.Map A A B where
  app p i j n e := (P.mul p i j n e).compr₂ (F.app p n)
  unit p := by
    change F.app p 0 (P.mul p 0 0 0 rfl _ _) = _
    rw [P.unit,(F.valid p).unit]
  chain p i j n e x y := by
    change B.d p n (F.app p n (P.mul p i j n e x y)) = _
    rw [← (F.valid p).chain,P.leibniz_degree,map_add,map_smul]
    rfl
  natural f i j n e x y := by
    change B.res f n (F.app _ n (P.mul _ i j n e x y)) = _
    rw [F.natural,P.natural]
    rfl

def beforeProduct : Tensor.Map A A B where
  app p i j n e := ((Q.mul p i j n e).comp (F.app p i)).compl₂ (F.app p j)
  unit p := by
    change Q.mul p 0 0 0 rfl (F.app p 0 (A.unit p)) (F.app p 0 (A.unit p)) = _
    rw [(F.valid p).unit,Q.unit]
  chain p i j n e x y := by
    change B.d p n (Q.mul p i j n e (F.app p i x) (F.app p j y)) = _
    rw [Q.leibniz_degree,← (F.valid p).chain,← (F.valid p).chain]
    rfl
  natural f i j n e x y := by
    change B.res f n (Q.mul _ i j n e (F.app _ i x) (F.app _ j y)) = _
    rw [Q.natural,F.natural,F.natural]
    rfl

variable (X : Type) [TopologicalSpace X]

def productPrimitive (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n+1) (x : A.Z X i) (y : A.Z X j) : B.forms X n :=
  ⟨fun p s => T.app p i j n e (x.val.val p s) (y.val.val p s),by
    unfold forms
    intro p q f s
    rw [T.natural,x.val.property f,y.val.property f]⟩

lemma productDifference (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n) (x : A.Z X i) (y : A.Z X j) (p : ℕ) (s : Simplex X p) :
    (F.onCycles X n (P.cycles X i j n e x y) -
      Q.cycles X i j n e (F.onCycles X i x) (F.onCycles X j y)).val.val p s =
      Tensor.post (T.app p) i j n e (x.val.val p s) (y.val.val p s) := by
  have he := T.valid p i j n e (x.val.val p s) (y.val.val p s)
  rw [Tensor.boundary_apply,A.closed_at X,A.closed_at X,LinearMap.map_zero₂,
    map_zero,smul_zero,add_zero,add_zero] at he
  exact he

lemma hom_product (T : Tensor.Homotopy (F.afterProduct P) (F.beforeProduct Q))
    (e : i+j=n) (x : A.Z X i) (y : A.Z X j) :
    F.hom X n (A.toH X n (P.cycles X i j n e x y)) =
      B.toH X n (Q.cycles X i j n e (F.onCycles X i x) (F.onCycles X j y)) := by
  rw [F.hom_toH,← sub_eq_zero,← map_sub]
  cases n with
  | zero =>
    have he : F.onCycles X 0 (P.cycles X i j 0 e x y) -
        Q.cycles X i j 0 e (F.onCycles X i x) (F.onCycles X j y) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext p s
      exact F.productDifference P Q X T e x y p s
    rw [he,map_zero]
  | succ n =>
    rw [B.zero_iff X]
    refine ⟨F.productPrimitive P Q X T e x y,Subtype.ext (funext fun p => funext fun s => ?_)⟩
    exact (F.productDifference P Q X T e x y p s).symm

theorem hom_cup (C : ∀ p, Contract A p) (b : Extend B) (x : A.H X i) (y : A.H X j) :
    F.hom X (i+j) (P.cup X i j x y) = Q.cup X i j (F.hom X i x) (F.hom X j y) := by
  obtain ⟨x,rfl⟩ := A.onto X i x
  obtain ⟨y,rfl⟩ := A.onto X j y
  exact F.hom_product P Q X (Tensor.homotopy _ _ C C b) rfl x y

end Map

theorem equivalence_cup (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p)
    (b : Extend B) (X : Type) [TopologicalSpace X] (P : Product A) (Q : Product B)
    (x : A.H X i) (y : A.H X j) :
    equivalence C a D b X (i+j) (P.cup X i j x y) =
      Q.cup X i j (equivalence C a D b X i x) (equivalence C a D b X j y) :=
  (comparison C b).hom_cup P Q X C b x y

end Diagram
end Monodromy.PL
