module

public import ArbitraryMonodromy.SingularOcticFree

@[expose] public section

/-! A symmetric neighbourhood of the two-torsion of the circle. Move
towards the nearest point of order dividing two by contracting the
centred real representative of the doubled angle. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology Set
open scoped unitInterval

def cut : ℝ := -(1/2)
def safe (a : Base) : Prop := a+a ≠ (cut : Base)
def coord (a : Base) : ℝ := (AddCircle.equivIco 1 cut (a+a)).val

lemma coe_coord (a : Base) : (coord a : Base) = a+a := AddCircle.coe_equivIco

lemma coord_mem {a : Base} (ha : safe a) : coord a ∈ Ioo cut (cut+1) := by
  have h : coord a ∈ Ico cut (cut+1) := (AddCircle.equivIco 1 cut (a+a)).property
  exact ⟨lt_of_le_of_ne h.1 (fun e => ha ((coe_coord a).symm.trans
    (congrArg (fun r : ℝ => (r : Base)) e.symm))),h.2⟩

lemma coord_eq {a : Base} {r : ℝ} (hr : r ∈ Ioo cut (cut+1))
    (h : (r:Base) = a+a) : coord a = r := by
  rw [coord,← h,AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self hr)]

lemma safe_of_coe {a : Base} {r : ℝ} (hr : r ∈ Ioo cut (cut+1))
    (h : (r:Base) = a+a) : safe a := by
  intro e
  have he := coord_eq hr h
  rw [coord,show a+a = (cut:Base) from e,
    AddCircle.equivIco_coe_eq (show cut ∈ Ico cut (cut+1) from
      ⟨le_rfl,lt_add_one _⟩)] at he
  exact hr.1.ne he

lemma zero_mem : (0:ℝ) ∈ Ioo cut (cut+1) := by constructor <;> norm_num [cut]

lemma order_two {a : Base} (ha : a+a = 0) : safe a ∧ coord a = 0 :=
  ⟨safe_of_coe zero_mem ((AddCircle.coe_zero _).trans ha.symm),
    coord_eq zero_mem ((AddCircle.coe_zero _).trans ha.symm)⟩

lemma safe_neg {a : Base} (ha : safe a) : safe (-a) ∧ coord (-a) = -coord a := by
  obtain ⟨h,h'⟩ := coord_mem ha
  have hr : -coord a ∈ Ioo cut (cut+1) := by
    unfold cut at *
    constructor <;> linarith
  have he : ((-coord a:ℝ):Base) = -a + -a := by rw [AddCircle.coe_neg,coe_coord,neg_add]
  exact ⟨safe_of_coe hr he,coord_eq hr he⟩

lemma coord_continuous {a : Base} (ha : safe a) : ContinuousAt coord a :=
  continuousAt_subtypeVal.comp ((AddCircle.continuousAt_equivIco 1 cut ha).comp (f := fun z : Base => z+z)
    (continuousAt_id.add continuousAt_id))

def slide (t : I) (a : Base) : Base := a - ((t.val * coord a / 2 : ℝ):Base)

lemma slide_zero (a : Base) : slide 0 a = a := by simp [slide]

lemma slide_add (t : I) (a : Base) :
    (((1-t.val)*coord a : ℝ):Base) = slide t a + slide t a := by
  rw [show (1-t.val)*coord a = coord a - (t.val*coord a / 2 + t.val*coord a / 2) by ring,
    AddCircle.coe_sub,AddCircle.coe_add,coe_coord,slide]
  abel

lemma slide_one (a : Base) : slide 1 a + slide 1 a = 0 := by
  rw [← slide_add]
  simp

lemma slide_mem (t : I) {a : Base} (ha : safe a) : safe (slide t a) := by
  refine safe_of_coe ?_ (slide_add t a)
  obtain ⟨h,h'⟩ := coord_mem ha
  have ht := t.property
  unfold cut at *
  rcases le_total (coord a) 0 with he|he
  · constructor
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 he]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) he]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) he]
    · nlinarith [mul_nonneg ht.1 he]

lemma slide_fixed (t : I) {a : Base} (ha : a+a = 0) : slide t a = a := by
  simp [slide,(order_two ha).2]

lemma slide_neg (t : I) {a : Base} (ha : safe a) : slide t (-a) = -slide t a := by
  rw [slide,slide,(safe_neg ha).2,mul_neg,neg_div,AddCircle.coe_neg]
  abel

end Monodromy.Singular.Octic
