module

public import ArbitraryMonodromy.FilteredDeckShape

@[expose] public section

/-! Simplicial lifts over a single simplex, and restriction to every
simplicial operator on the base simplex. -/

noncomputable section
namespace Monodromy.PL.Shape
variable {S T : Shape} (π : T.Hom S) {p q r n m : ℕ} (s : S.obj p)

def Fibre : Shape where
  obj n := {a : (Fin (n+1) →o Fin (p+1)) × T.obj n // π.app n a.2 = S.face s a.1}
  face a f := ⟨(a.val.1.comp f,T.face a.val.2 f),by
    change π.app _ (T.face a.val.2 f) = S.face s (a.val.1.comp f)
    rw [π.natural,a.property,S.face_comp]⟩
  face_id a := Subtype.ext (Prod.ext rfl (T.face_id _))
  face_comp a f g := Subtype.ext (Prod.ext rfl (T.face_comp _ _ _))

namespace Fibre

def fst : (Fibre π s).Hom (standard p) where
  app _ a := a.val.1
  natural _ _ := rfl

def snd : (Fibre π s).Hom T where
  app _ a := a.val.2
  natural _ _ := rfl

def sub (f : Fin (q+1) →o Fin (p+1)) :
    (Fibre π (S.face s f)).Hom (Fibre π s) where
  app _ a := ⟨(f.comp a.val.1,a.val.2),a.property.trans (S.face_comp s f a.val.1)⟩
  natural _ _ := rfl

lemma square : π.comp (snd π s) = (S.cell s).comp (fst π s) :=
  Hom.ext fun _ a => a.property

lemma sub_fst (f : Fin (q+1) →o Fin (p+1)) :
    (fst π s).comp (sub π s f) = (restrict f).comp (fst π (S.face s f)) := rfl

lemma sub_snd (f : Fin (q+1) →o Fin (p+1)) :
    (snd π s).comp (sub π s f) = snd π (S.face s f) := rfl

def lift {A : Shape} (f : A.Hom (standard p)) (g : A.Hom T)
    (e : π.comp g = (S.cell s).comp f) : A.Hom (Fibre π s) where
  app n a := ⟨(f.app n a,g.app n a),congrArg (fun h => h.app n a) e⟩
  natural a h := Subtype.ext (Prod.ext (f.natural a h) (g.natural a h))

lemma lift_fst {A : Shape} (f : A.Hom (standard p)) (g : A.Hom T)
    (e : π.comp g = (S.cell s).comp f) : (fst π s).comp (lift π s f g e) = f := rfl

lemma lift_snd {A : Shape} (f : A.Hom (standard p)) (g : A.Hom T)
    (e : π.comp g = (S.cell s).comp f) : (snd π s).comp (lift π s f g e) = g := rfl

end Fibre
end Monodromy.PL.Shape
