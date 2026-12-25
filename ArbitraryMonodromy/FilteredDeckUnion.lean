module

public import ArbitraryMonodromy.FilteredDeckExtend

@[expose] public section

/-! Gluing partial forms. The members of the cover may have
self-intersections, and they need not cover the whole shape. -/

noncomputable section
namespace Monodromy.PL.Shape
variable {A : Shape} {ι : Type} {B : ι → Shape} (f : ∀ i, (B i).Hom A)

def union : Shape where
  obj n := {a : A.obj n // ∃ i, ∃ b : (B i).obj n, (f i).app n b = a}
  face a g := ⟨A.face a.val g,by
    obtain ⟨i,b,e⟩ := a.property
    exact ⟨i,(B i).face b g,((f i).natural b g).trans (congrArg (fun x => A.face x g) e)⟩⟩
  face_id _ := Subtype.ext (A.face_id _)
  face_comp _ _ _ := Subtype.ext (A.face_comp _ _ _)

def unionIn : (union f).Hom A where
  app _ a := a.val
  natural _ _ := rfl

theorem glue {n : ℕ} (x : ∀ i, (B i).forms.obj n)
    (compatible : ∀ i j p (b : (B i).obj p) (c : (B j).obj p), (f i).app p b = (f j).app p c →
      ((B i).evaluate b).map n (x i) = ((B j).evaluate c).map n (x j)) :
    ∃ z : A.forms.obj n, ∀ i, (f i).pull.map n z = x i := by
  have data (p : ℕ) (a : (union f).obj p) :
      ∃ y : (DGA.stage Cylinder.cone p).obj n,
        ∀ i (b : (B i).obj p), (f i).app p b = a.val →
          y = ((B i).evaluate b).map n (x i) := by
    obtain ⟨i,b,e⟩ := a.property
    exact ⟨_,fun j c h => compatible i j p b c (e.trans h.symm)⟩
  choose y hy using data
  have hc : y ∈ (DGA.diagram Cylinder.cone).deckForms (union f) n := by
    intro p q g a
    obtain ⟨i,b,e⟩ := a.property
    have e' : (f i).app q ((B i).face b g.toOrderHom) =
        ((union f).face a g.toOrderHom).val :=
      ((f i).natural b g.toOrderHom).trans (congrArg (fun u => A.face u g.toOrderHom) e)
    exact (congrArg ((DGA.restrict Cylinder.cone g).map n) (hy p a i b e)).trans
      ((evaluate_face b g n (x i)).trans (hy q _ i _ e').symm)
  obtain ⟨z,hz⟩ := (unionIn f).pull_surjective (fun _ _ _ h => Subtype.ext h) n ⟨y,hc⟩
  refine ⟨z,fun i => ?_⟩
  apply Subtype.ext
  funext p b
  let a : (union f).obj p := ⟨(f i).app p b,i,b,rfl⟩
  exact (congrArg (((union f).evaluate a).map n) hz).trans (hy p a i b rfl)

end Monodromy.PL.Shape
