module

public import ArbitraryMonodromy.FilteredWedge

@[expose] public section

/-! Contract both punctured summands in the overlap of a cover of a
wedge. On either open set, contract just one coordinate. -/

noncomputable section
namespace Monodromy.Singular.Sphere.Wedge
open Module
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Shell E)

abbrev A := chartSet (-b)
abbrev U : Set (W b) := {z | z.val.2 ∈ A b}
abbrev V : Set (W b) := {z | z.val.1 ∈ A b}
abbrev UV := (U b ∩ V b : Set (W b))

lemma base_mem : b ∈ A b := ne_neg_of_mem_sphere ℝ one_ne_zero b

lemma cover : U b ∪ V b = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  rcases z.property with h|h
  · exact .inr (show z.val.1 ∈ A b from h.symm ▸ base_mem b)
  · exact .inl (show z.val.2 ∈ A b from h.symm ▸ base_mem b)

lemma acyclic (k : Type) [Field k] : MV.Acyclic k (U b) (V b) :=
  MV.acyclic k ((chart_open (-b)).preimage (show Continuous (fun z : W b => z.val.2) by fun_prop))
    ((chart_open (-b)).preimage (show Continuous (fun z : W b => z.val.1) by fun_prop)) (cover b)

variable (d : ℕ) [Fact (finrank ℝ E = d+1)]

def deform : C(I × A b,A b) where
  toFun z := (chart d (-b)).symm ((1-(z.1:ℝ)) • chart d (-b) z.2)
  continuous_toFun := by fun_prop

lemma deform_zero (z : A b) : deform b d (0,z) = z := by
  change (chart d (-b)).symm ((1-(0:ℝ)) • chart d (-b) z) = z
  rw [sub_zero,one_smul,Homeomorph.symm_apply_apply]

lemma deform_one (z : A b) : (deform b d (1,z)).val = b := by
  change ((chart d (-b)).symm ((1-(1:ℝ)) • chart d (-b) z)).val = b
  rw [sub_self,zero_smul,← antipode_chart d (-b),Homeomorph.symm_apply_apply]
  exact neg_neg b

lemma deform_fixed (t : I) (z : A b) (hz : z.val = b) : (deform b d (t,z)).val = b := by
  have he : z = antipode (-b) := Subtype.ext (hz.trans (neg_neg b).symm)
  change ((chart d (-b)).symm ((1-(t:ℝ)) • chart d (-b) z)).val = b
  rw [he,antipode_chart,smul_zero,← antipode_chart d (-b),Homeomorph.symm_apply_apply]
  exact neg_neg b

def first : C(U b,Shell E) := ⟨fun z => z.val.val.1,by fun_prop⟩
def second : C(V b,Shell E) := ⟨fun z => z.val.val.2,by fun_prop⟩

def deformationU : ContinuousMap.Homotopy (MV.inc (U b)) ((in₀ b).comp (first b)) where
  toFun z := ⟨(z.2.val.val.1,(deform b d (z.1,⟨z.2.val.val.2,z.2.property⟩)).val),
    z.2.val.property.imp_right (deform_fixed b d z.1 _)⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val (deform_zero b d ⟨_,z.property⟩))
  map_one_left z := Subtype.ext (Prod.ext rfl (deform_one b d ⟨_,z.property⟩))

def deformationV : ContinuousMap.Homotopy (MV.inc (V b)) ((in₁ b).comp (second b)) where
  toFun z := ⟨((deform b d (z.1,⟨z.2.val.val.1,z.2.property⟩)).val,z.2.val.val.2),
    z.2.val.property.imp_left (deform_fixed b d z.1 _)⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (deform_zero b d ⟨_,z.property⟩)) rfl
  map_one_left z := Subtype.ext (Prod.ext (deform_one b d ⟨_,z.property⟩) rfl)

def origin : UV b := ⟨⟨(b,b),.inl rfl⟩,base_mem b,base_mem b⟩

def deformationUV : ContinuousMap.Homotopy (ContinuousMap.id (UV b))
    (ContinuousMap.const _ (origin b)) where
  toFun z :=
    ⟨⟨((deform b d (z.1,⟨z.2.val.val.1,z.2.property.2⟩)).val,
        (deform b d (z.1,⟨z.2.val.val.2,z.2.property.1⟩)).val),
      z.2.val.property.imp (deform_fixed b d z.1 _) (deform_fixed b d z.1 _)⟩,
      (deform b d (z.1,⟨z.2.val.val.2,z.2.property.1⟩)).property,
      (deform b d (z.1,⟨z.2.val.val.1,z.2.property.2⟩)).property⟩
  continuous_toFun := by fun_prop
  map_zero_left z := Subtype.ext (Subtype.ext (Prod.ext
    (congrArg Subtype.val (deform_zero b d ⟨_,z.property.2⟩))
    (congrArg Subtype.val (deform_zero b d ⟨_,z.property.1⟩))))
  map_one_left z := Subtype.ext (Subtype.ext (Prod.ext
    (deform_one b d ⟨_,z.property.2⟩) (deform_one b d ⟨_,z.property.1⟩)))

include d in
lemma contractible : ContractibleSpace (UV b) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨origin b,⟨deformationUV b d⟩⟩

end Monodromy.Singular.Sphere.Wedge
