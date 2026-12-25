module

public import ArbitraryMonodromy.DescendDeck
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

/-! A based loop can be realized by moving the entire space through
self-maps when its class belongs to the evaluation subgroup. This
property passes to the component of the basepoint. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems CategoryTheory LoopOps
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : X}

abbrev Motion (X : Type) [TopologicalSpace X] :=
  (ContinuousMap.id X).Homotopy (ContinuousMap.id X)

def Mobile (b : X) : Prop := ∀ p : O b, ∃ E : Motion X, (E.evalAt b).Homotopic p

lemma mobile_congr (e : X ≃ₜ Y) (b : X) (hm : Mobile (e b)) : Mobile b := by
  intro p
  obtain ⟨F,hF⟩ := hm (loopCongr e b p)
  let H : Motion X := {
    toFun t := e.symm (F (t.1,e t.2))
    continuous_toFun := by fun_prop
    map_zero_left x := (congrArg e.symm (F.map_zero_left _)).trans (e.symm_apply_apply _)
    map_one_left x := (congrArg e.symm (F.map_one_left _)).trans (e.symm_apply_apply _) }
  refine ⟨H,(tag_eq _ _).mp (tag_path _ _ ((joined_equiv (loopCongr e b) _ _).mpr ?_))⟩
  have he : loopCongr e b (H.evalAt b) = F.evalAt (e b) :=
    Path.ext (funext fun _ => e.apply_symm_apply _)
  rw [he]
  exact tag_joined _ _ ((tag_eq _ _).mpr hF)

def restrictMotion (E : Motion X) (b : X) : Motion (pathComponent b) where
  toFun t := ⟨E (t.1,t.2.val),show Joined b _ from
    (show Joined b t.2.val from t.2.property).trans (loop_mem (E.evalAt t.2.val) t.1)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (E.map_zero_left _)
  map_one_left x := Subtype.ext (E.map_one_left _)

lemma mobile_component (hm : Mobile b) : Mobile (root b) := by
  intro p
  obtain ⟨E,hE⟩ := hm (loopsComponent b p)
  refine ⟨restrictMotion E b,(tag_eq _ _).mp ?_⟩
  exact (componentGroup b).injective ((tag_eq _ _).mpr hE)

def trajectory (E : Motion X) (x : X) : O x := E.evalAt x

lemma track (E : Motion X) (x y : X) (f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    f ≫ (tag (trajectory E y)).asHom = (tag (trajectory E x)).asHom ≫ f := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x y from f)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = f at hp
  rw [←hp]
  exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt E p)

lemma motion_turn [PathConnectedSpace X] (E : Motion X) (b x : X) :
    loop b (tag (trajectory E x)).asHom = tag (trajectory E b) := by
  have he := track E b x (path b ⟨x⟩).hom
  unfold loop
  rw [← Category.assoc,he,Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma Mobile.motion (hm : Mobile b) (a : G b) :
    ∃ E : Motion X, tag (trajectory E b) = a := by
  obtain ⟨E,hE⟩ := hm (rep a)
  exact ⟨E,((tag_eq _ _).mpr hE).trans (tag_rep a)⟩

lemma Mobile.comm (hm : Mobile b) (a g : G b) : a*g = g*a := by
  obtain ⟨E,rfl⟩ := hm.motion a
  exact congrArg CategoryTheory.End.of (track E b b g.asHom)

end Monodromy.Singular.Deck
