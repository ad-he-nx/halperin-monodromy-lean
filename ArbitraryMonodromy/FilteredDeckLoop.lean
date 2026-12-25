module

public import ArbitraryMonodromy.FilteredDeckEndpoint
public import ArbitraryMonodromy.FilteredDeckReduce

@[expose] public section

/-! The simplicial fibre over the identity-labelled vertex is precisely
the singular set of the component of the constant loop. -/

noncomputable section
namespace Monodromy.PL.Deck
open Singular Singular.BasedPath Singular.LoopOps Shape
variable {X : Type} [TopologicalSpace X] (b : X) {n : ℕ}

def includeLoop : C(K b,Total b) where
  toFun p := ((loops b).symm p.val).val
  continuous_toFun := by fun_prop

variable [PathConnectedSpace X]

abbrev fibre := Fibre (projection b) (vertex b)

lemma loop_projection :
    (projection b).comp (ofMap (includeLoop b)) =
      ((shape b).cell (vertex b)).comp (Shape.point (singular (K b))) := by
  apply Hom.ext
  intro n s
  change Simplex (K b) n at s
  change (projection b).app n ((includeLoop b).comp s) =
    (shape b).face (vertex b) (OrderHom.const _ 0)
  rw [vertex_face]
  refine Prod.ext ?_ ?_
  · exact ContinuousMap.ext fun t => (s t).val.target
  · change label b (includeLoop b (s (first n))) = 1
    exact (label_iff b ((loops b).symm (s (first n)).val)).mpr (s (first n)).property

def ofLoop : (singular (K b)).Hom (fibre b) :=
  Fibre.lift (projection b) (vertex b) (Shape.point _) (ofMap (includeLoop b)) (loop_projection b)

lemma ofLoop_snd :
    (Fibre.snd (projection b) (vertex b)).comp (ofLoop b) = ofMap (includeLoop b) := rfl

def extract (a : (fibre b).obj n) : Simplex (Fib.fibre (endpoint b) b) n where
  toFun x := ⟨(show Simplex (Total b) n from a.val.2) x,
    DFunLike.congr_fun (congrArg Prod.fst a.property) x⟩
  continuous_toFun := by fun_prop

lemma extract_mem (a : (fibre b).obj n) (x : Delta n) : loops b (extract b a x) ∈ K b := by
  have hc : label b (extract b a (first n)).val = 1 :=
    congrArg Prod.snd (a.property.trans (vertex_face b a.val.1))
  have hs := Pieces.single tag tag_path ((loops b).toContinuousMap.comp (extract b a))
    (show loops b (extract b a x) ∈ _ from ⟨x,rfl⟩)
  exact (show tag (loops b (extract b a x)) = tag (loops b (extract b a (first n))) from hs).trans
    ((label_iff b _).mp hc)

def toLoop : (fibre b).Hom (singular (K b)) where
  app _ a := ⟨fun x => ⟨loops b (extract b a x),extract_mem b a x⟩,by fun_prop⟩
  natural _ _ := rfl

lemma toLoop_ofLoop :
    (toLoop b).comp (ofLoop b) = Hom.id (singular (K b)) := rfl

lemma ofLoop_toLoop :
    (ofLoop b).comp (toLoop b) = Hom.id (fibre b) := by
  apply Hom.ext
  intro n a
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply OrderHom.ext
  funext i
  exact Fin.ext (by omega)

theorem ofLoop_bijective (n : ℕ) : Function.Bijective ((ofLoop b).app n) :=
  Function.bijective_iff_has_inverse.mpr ⟨(toLoop b).app n,fun _ => rfl,
    fun a => congrArg (fun f => f.app n a) (ofLoop_toLoop b)⟩

abbrev loopForms : (fibre b).forms.Hom (rationalForms (K b)) := (ofLoop b).pull

theorem loopForms_bijective (n : ℕ) : Function.Bijective ((loopForms b).map n) :=
  Function.bijective_iff_has_inverse.mpr ⟨(toLoop b).pull.map n,
    fun a => congrArg (fun f => f.pull.map n a) (ofLoop_toLoop b),fun _ => rfl⟩

theorem loopForms_quasi : (loopForms b).QuasiIso := by
  intro n
  have h := congrArg (fun f => f.pull.mapH n) (ofLoop_toLoop b)
  rw [Hom.pull_comp,DGA.Hom.mapH_comp,Hom.pull_id,DGA.Hom.mapH_id] at h
  have e := congrArg (fun f => f.pull.mapH n) (toLoop_ofLoop b)
  rw [Hom.pull_comp,DGA.Hom.mapH_comp,Hom.pull_id,DGA.Hom.mapH_id] at e
  exact Function.bijective_iff_has_inverse.mpr
    ⟨(toLoop b).pull.mapH n,DFunLike.congr_fun h,DFunLike.congr_fun e⟩

lemma loopForms_snd :
    (loopForms b).comp (Fibre.snd (projection b) (vertex b)).pull =
      DGA.pull Cylinder.cone (includeLoop b) := rfl

end Monodromy.PL.Deck
