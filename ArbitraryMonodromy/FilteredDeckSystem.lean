module

public import ArbitraryMonodromy.BarSystem
public import ArbitraryMonodromy.FilteredDeckFibre
public import ArbitraryMonodromy.FilteredDeckForms

@[expose] public section

/-! Restriction of rational forms to simplices and their pullbacks. -/

noncomputable section
namespace Monodromy.PL
open Shape Bar
variable {S T : Shape} {p q r n : ℕ}

namespace Shape.Fibre
variable (π : T.Hom S) {a : S.obj p} {b : S.obj q} {c : S.obj r}

def along (f : Bar.Ord q p) (e : S.face a f = b) : (Fibre π b).Hom (Fibre π a) where
  app _ x := ⟨(f.comp x.val.1,x.val.2),x.property.trans (compose (g:=x.val.1) e rfl).symm⟩
  natural _ _ := rfl

lemma along_sub (f : Bar.Ord q p) :
    along π f (show S.face a f = S.face a f from rfl) = sub π a f := rfl

lemma along_fst (f : Bar.Ord q p) (e : S.face a f = b) :
    (fst π a).comp (along π f e) = (restrict f).comp (fst π b) := rfl

lemma along_snd (f : Bar.Ord q p) (e : S.face a f = b) :
    (snd π a).comp (along π f e) = snd π b := rfl

lemma along_id (a : S.obj p) :
    along π OrderHom.id (S.face_id a) = Hom.id (Fibre π a) := rfl

lemma along_comp (f : Bar.Ord q p) (g : Bar.Ord r q)
    (e : S.face a f = b) (h : S.face b g = c) (k : S.face a (f.comp g) = c) :
    (along π f e).comp (along π g h) = along π (f.comp g) k := rfl

end Shape.Fibre

namespace Bar
variable (π : T.Hom S) {a : S.obj p} {b : S.obj q} {c : S.obj r}

def liftSystem : System S where
  obj a := co (Fibre π a).forms
  res f e := chain (Fibre.along π f e).pull
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := rfl

def baseSystem (S : Shape) : System S where
  obj {p} _ := co (standard p).forms
  res f _ := chain (restrict f).pull
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := rfl

theorem lift_coherent (x : T.forms.obj n) :
    (liftSystem π).Coherent (n := n) (fun _ a => (Fibre.snd π a).pull.map n x) :=
  fun _ _ _ _ _ _ => rfl

theorem base_coherent (S : Shape) (x : S.forms.obj n) :
    (baseSystem S).Coherent (n := n) (fun _ a => (S.cell a).pull.map n x) := by
  intro p q a b f e
  subst b
  exact congrArg (fun u => u.pull.map n x) (S.cell_face a f).symm

end Bar
end Monodromy.PL
