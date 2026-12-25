module

public import ArbitraryMonodromy.FilteredProduct
public import ArbitraryMonodromy.Collapse

@[expose] public section

/-! The collapse argument applied directly to a functor of filtered
complexes. The only required comparisons are on the second page. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module LocalSystems Pages
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]

abbrev sequences (H : System k X ⥤ Filtered.{u,w} k) :
    LocalSystems.Sequence.{u,v,w} k X := H ⋙ functor 2

lemma sumIndex {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l) :
    ((a,i) : Index) + (b,j) = (t,l) := Prod.ext e f

abbrev Pairing (H : System k X ⥤ Filtered.{u,w} k) :=
  ∀ {M N R}, LocalSystems.Pair M N R → Pair (H.obj M) (H.obj N) (H.obj R)

variable {H : System k X ⥤ Filtered.{u,w} k} {A : FundamentalGroupoid X → Type u}
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] {F : Fibre k A}
    {C : Cohomology.{u,v,w} k X} {M N R : System k X}

def Second (I : Formula F (sequences H) C) (gr : F.Graded) (P : Pairing H) : Prop :=
  ∀ {M N R} (c : LocalSystems.Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
    (x : (H.obj M).E 2 (a,i)) (y : (H.obj N).E 2 (b,j)),
    (I.iso R t l).hom.hom ((P c).onE 2 (sumIndex e f) x y) =
      Serre.sign k (i*b) • C.cup (Fibre.pair gr c f) a b t e
        ((I.iso M a i).hom.hom x) ((I.iso N b j).hom.hom y)

lemma d_eq (n : ℕ) (M : System k X) (a i : ℤ) :
    Pages.d (sequences H).obj n M a i =
      (H.obj M).δ (r := number n) (i := (a,i)) (j := (a+number n,i+(1-number n))) rfl := by
  exact congrArg ModuleCat.Hom.hom ((H.obj M).arrow_eq rfl)

def products (I : Formula F (sequences H) C) (gr : F.Graded)
    (P : Pairing H) (h₂ : Second I gr P) : LocalSystems.Products I gr where
  cup n _ _ _ c _ _ _ _ _ _ e f := (P c).onE (number n) (sumIndex e f)
  second := h₂
  next := by
    intro n h M N R c a i b j t l e f x y
    exact (P c).identify_cup (sumIndex e f)
      (show number n + 1 = number (n+1) by unfold number; omega) (ge_two n) (ge_two (n+1))
      (h.all M _ _) (h.all M _ _) (h.all N _ _) (h.all N _ _) (h.all R _ _) (h.all R _ _) x y
  leibniz := by
    intro n M N R c a i b j t l e f x y
    rw [d_eq,d_eq,d_eq]
    exact (P c).leibniz_E rfl rfl rfl (sumIndex e f)
      (sumIndex (by omega) (by omega)) (sumIndex (by omega) (by omega)) x y

theorem collapse [PathConnectedSpace X] (b : X) (W : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) (field : FieldRange k (A ⟨b⟩))
    (I : Formula F (sequences H) C) (P : Pairing H)
    (h₂ : Second I (F.graded b W) P) : Pages.Collapse (sequences H).obj :=
  I.collapse b F W even field (products I _ P h₂)

end Monodromy.Filtered
