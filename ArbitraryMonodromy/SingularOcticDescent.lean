module

public import ArbitraryMonodromy.SingularOcticNeighbourhood

@[expose] public section

/-! The two equivariant neighbourhood deformations and their consequence
for paths. The endpoint of each path downstairs lifts to the component
of any chosen lift of the starting point. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology Set
open scoped unitInterval

def reduce : C(Above,D) where
  toFun x := ⟨shrink 1 x.val,shrink_one _⟩
  continuous_toFun := (continuous_subtypeVal.comp
    (motion.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

def includeD : C(D,Above) :=
  ⟨Set.inclusion (D_subset.trans preV.symm.subset),continuous_of_discreteTopology⟩

def retractD : ContinuousMap.Homotopy (ContinuousMap.id Above) (includeD.comp reduce) where
  toContinuousMap := motion
  map_zero_left x := Subtype.ext (shrink_zero x.val)
  map_one_left _ := rfl

def upstairs : ContinuousMap.HomotopyEquiv Above D where
  toFun := reduce
  invFun := includeD
  left_inv := ⟨retractD.symm⟩
  right_inv := by
    have he : reduce.comp includeD = ContinuousMap.id D :=
      ContinuousMap.ext fun x => Subtype.ext (shrink_fixed 1 x.property)
    rw [he]

abbrev p := q.restrictPreimage V

lemma quotient_p : IsQuotientMap p := quotient_map.restrictPreimage_isOpen openV

def rep (v : V) : Above := (quotient_p.surjective v).choose

lemma proj_rep (v : V) : p (rep v) = v := (quotient_p.surjective v).choose_spec

lemma related (t : I) (x y : Above) (h : p x = p y) :
    p (motion (t,x)) = p (motion (t,y)) := by
  obtain ⟨g,hg⟩ := (fibres _ _).mp (congrArg Subtype.val h)
  apply Subtype.ext
  change q (shrink t x.val) = q (shrink t y.val)
  rw [← hg,shrink_equivariant t g (above_mem x),q_smul]

def motionDown : C(I × V,V) where
  toFun y := p (motion (y.1,rep y.2))
  continuous_toFun := by
    apply quotient_p.continuous_lift_prod_right
    have he (x : I × Above) : p (motion (x.1,rep (p x.2))) = p (motion x) :=
      related _ _ _ (proj_rep _)
    simp_rw [he]
    exact p.continuous.comp motion.continuous

lemma down_lift (t : I) (x : Above) : motionDown (t,p x) = p (motion (t,x)) :=
  related _ _ _ (proj_rep _)

def reduceDown : C(V,B) where
  toFun v := ⟨(motionDown (1,v)).val,⟨_,shrink_one (rep v).val,rfl⟩⟩
  continuous_toFun := (continuous_subtypeVal.comp
    (motionDown.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

def includeB : C(B,V) := ⟨Set.inclusion B_subset,continuous_of_discreteTopology⟩

def retractB : ContinuousMap.Homotopy (ContinuousMap.id V) (includeB.comp reduceDown) where
  toContinuousMap := motionDown
  map_zero_left v := by
    obtain ⟨x,rfl⟩ := quotient_p.surjective v
    exact (down_lift 0 x).trans (congrArg p (retractD.apply_zero x))
  map_one_left _ := rfl

lemma reduceDown_lift (x : Above) : (reduceDown (p x)).val = q (shrink 1 x.val) :=
  congrArg Subtype.val (down_lift 1 x)

lemma reduceDown_include : reduceDown.comp includeB = ContinuousMap.id B := by
  apply ContinuousMap.ext
  rintro ⟨_,x,hx,rfl⟩
  let y : Above := ⟨x,preV.symm.subset (D_subset hx)⟩
  apply Subtype.ext
  exact (reduceDown_lift y).trans (congrArg q (shrink_fixed 1 hx))

def downstairs : ContinuousMap.HomotopyEquiv V B where
  toFun := reduceDown
  invFun := includeB
  left_inv := ⟨retractB.symm⟩
  right_inv := by rw [reduceDown_include]

lemma path (x y : q ⁻¹' V)
    (h : Joined (V.restrictPreimage q x) (V.restrictPreimage q y)) :
    ∃ (g : G) (hg : g • y.val ∈ q ⁻¹' V), Joined x ⟨g • y.val,hg⟩ := by
  obtain ⟨r⟩ := h.map reduceDown.continuous
  have he : reduceDown (p y) = reduceDown (p x) :=
    r.target.symm.trans ((r.continuous.isConst_of_preconnectedSpace 1 0).trans r.source)
  obtain ⟨g,hg⟩ := (fibres _ _).mp ((reduceDown_lift y).symm.trans
    ((congrArg Subtype.val he).trans (reduceDown_lift x)))
  have hy : g • y.val ∈ q ⁻¹' V := by
    change q (g • y.val) ∈ V
    rw [q_smul]
    exact y.property
  let z : Above := ⟨g • y.val,hy⟩
  have hz : (includeD.comp reduce) z = (includeD.comp reduce) x :=
    Subtype.ext ((shrink_equivariant 1 g (above_mem y)).trans hg)
  have a : Joined x ((includeD.comp reduce) x) := ⟨retractD.evalAt x⟩
  have b : Joined z ((includeD.comp reduce) z) := ⟨retractD.evalAt z⟩
  rw [hz] at b
  exact ⟨g,hy,a.trans b.symm⟩

end Monodromy.Singular.Octic
