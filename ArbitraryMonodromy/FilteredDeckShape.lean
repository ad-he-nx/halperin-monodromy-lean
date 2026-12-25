module

public import ArbitraryMonodromy.FilteredDiagram
public import ArbitraryMonodromy.SingularSimplex

@[expose] public section

/-! A simplicial set indexed by the nonempty finite ordinals.
A simplex specifies a map from the corresponding representable.
The forms functor will require compatibility only on faces. -/

noncomputable section
namespace Monodromy.PL
open Singular

structure Shape where
  obj (p : ℕ) : Type
  face {p q : ℕ} (s : obj p) (f : Fin (q+1) →o Fin (p+1)) : obj q
  face_id {p : ℕ} (s : obj p) : face s OrderHom.id = s
  face_comp {p q t : ℕ} (s : obj p)
    (f : Fin (q+1) →o Fin (p+1)) (g : Fin (t+1) →o Fin (q+1)) :
    face (face s f) g = face s (f.comp g)

namespace Shape
variable {A B C D : Shape} {p q t : ℕ}

structure Hom (A B : Shape) where
  app (p : ℕ) : A.obj p → B.obj p
  natural {p q : ℕ} (s : A.obj p) (f : Fin (q+1) →o Fin (p+1)) :
    app q (A.face s f) = B.face (app p s) f

@[ext]
theorem Hom.ext {f g : A.Hom B} (h : ∀ p s, f.app p s = g.app p s) : f = g := by
  cases f
  cases g
  congr
  exact funext fun p => funext (h p)

def Hom.id (A : Shape) : A.Hom A where
  app _ x := x
  natural _ _ := rfl

def Hom.comp (f : B.Hom C) (g : A.Hom B) : A.Hom C where
  app p s := f.app p (g.app p s)
  natural s a := by rw [g.natural,f.natural]

lemma Hom.comp_app (f : B.Hom C) (g : A.Hom B) (s : A.obj p) :
    (f.comp g).app p s = f.app p (g.app p s) := rfl

lemma Hom.assoc (f : C.Hom D) (g : B.Hom C) (h : A.Hom B) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

def standard (p : ℕ) : Shape where
  obj q := Fin (q+1) →o Fin (p+1)
  face s f := s.comp f
  face_id _ := rfl
  face_comp _ _ _ := rfl

def restrict (f : Fin (q+1) →o Fin (p+1)) : (standard q).Hom (standard p) where
  app _ s := f.comp s
  natural _ _ := rfl

def cell (A : Shape) (s : A.obj p) : (standard p).Hom A where
  app _ f := A.face s f
  natural f g := (A.face_comp s f g).symm

lemma cell_app (s : A.obj p) (f : Fin (q+1) →o Fin (p+1)) :
    (A.cell s).app q f = A.face s f := rfl

lemma cell_face (s : A.obj p) (f : Fin (q+1) →o Fin (p+1)) :
    A.cell (A.face s f) = (A.cell s).comp (restrict f) :=
  Hom.ext fun _ g => A.face_comp s f g

lemma Hom.cell (f : A.Hom B) (s : A.obj p) :
    f.comp (A.cell s) = B.cell (f.app p s) := Hom.ext fun _ g => f.natural s g

def singular (X : Type) [TopologicalSpace X] : Shape where
  obj p := Simplex X p
  face s f := s.comp (onDelta f)
  face_id s := by rw [onDelta_id];rfl
  face_comp s f g := by rw [onDelta_comp];rfl

def ofMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    (singular X).Hom (singular Y) where
  app _ s := f.comp s
  natural _ _ := rfl

end Shape
end Monodromy.PL
