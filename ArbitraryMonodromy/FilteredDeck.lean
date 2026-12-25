module

public import ArbitraryMonodromy.FilteredDeckRead
public import ArbitraryMonodromy.DescendDeck

@[expose] public section

/-! Rational forms on the universal cover of the singular simplicial
set. The forgetful projection is contravariant and agrees with ordinary
pullback on cohomology. For simply connected spaces the projection
is already an isomorphism of simplicial sets. -/

noncomputable section
namespace Monodromy.PL.Deck
open Singular
variable {X : Type} [TopologicalSpace X] {i j : ℕ}

section
variable [PathConnectedSpace X] (b : X)

def shape : Shape where
  obj := Singular.Deck.Simple b
  face := Singular.Deck.face b
  face_id := Singular.Deck.face_id b
  face_comp := Singular.Deck.face_comp b

def forgetMap : (shape b).Hom (Shape.singular X) where
  app _ s := s.1
  natural _ _ := rfl

abbrev forms := (shape b).forms

def forget : (rationalForms X).Hom (forms b) := (forgetMap b).pull

def equiv (n : ℕ) : (forms b).H n ≃ₗ[ℚ] Singular.Deck.H b n :=
  (shape b).equiv n

lemma equiv_cup (x : (forms b).H i) (y : (forms b).H j) :
    equiv b (i+j) ((forms b).cup i j x y) =
      Singular.Deck.cupH (equiv b i x) (equiv b j y) :=
  Shape.equiv_cup (A := shape b) x y

lemma forget_equiv (n : ℕ) (x : (rationalForms X).H n) :
    equiv b n ((forget b).mapH n x) = Singular.Deck.pull b n (rational X n x) := by
  obtain ⟨x,rfl⟩ := (rationalForms X).onto n x
  rfl

end

section
variable [SimplyConnectedSpace X] (b : X)

lemma unique_label : Subsingleton (Singular.Deck.G b) :=
  ⟨fun _ _ => CategoryTheory.End.ext
    ((inferInstance : Subsingleton (Path.Homotopic.Quotient b b)).elim _ _)⟩

def trivialization : (Shape.singular X).Hom (shape b) where
  app _ s := (s,1)
  natural _ _ := Prod.ext rfl ((unique_label b).elim _ _)

lemma trivialization_forget :
    (trivialization b).comp (forgetMap b) = Shape.Hom.id (shape b) :=
  Shape.Hom.ext fun _ _ => Prod.ext rfl ((unique_label b).elim _ _)

lemma forget_trivialization :
    (forgetMap b).comp (trivialization b) = Shape.Hom.id (Shape.singular X) := rfl

def descend : (forms b).Hom (rationalForms X) := (trivialization b).pull

lemma descend_forget :
    (descend b).comp (forget b) = DGA.Hom.id (rationalForms X) := rfl

lemma forget_descend :
    (forget b).comp (descend b) = DGA.Hom.id (forms b) :=
  congrArg Shape.Hom.pull (trivialization_forget b)

lemma forget_bijective (n : ℕ) : Function.Bijective ((forget b).map n) :=
  Function.bijective_iff_has_inverse.mpr ⟨(descend b).map n,fun _ => rfl,
    fun x => congrArg (fun f => f.map n x) (forget_descend b)⟩

lemma forget_quasi : (forget b).QuasiIso := by
  intro n
  refine Function.bijective_iff_has_inverse.mpr ⟨(descend b).mapH n,fun x => ?_,fun x => ?_⟩
  · have h := DGA.Hom.mapH_comp (forget b) (descend b) n
    rw [descend_forget,DGA.Hom.mapH_id] at h
    exact DFunLike.congr_fun h.symm x
  · have h := DGA.Hom.mapH_comp (descend b) (forget b) n
    rw [forget_descend,DGA.Hom.mapH_id] at h
    exact DFunLike.congr_fun h.symm x

end
end Monodromy.PL.Deck
