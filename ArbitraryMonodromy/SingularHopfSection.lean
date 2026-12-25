module

public import ArbitraryMonodromy.SingularHopf

@[expose] public section

/-! Continuous sections over the affine charts of the Hopf bundle.
The phase of a vector relative to a unit vector on its line is given
by their inner product. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf

variable {ι : Type} [Fintype ι] (i : ι)

def vector : C(domain i,EuclideanSpace ℂ ι) :=
  ⟨fun l => WithLp.toLp 2 (coord i l),(PiLp.continuous_toLp 2 _).comp (coord i).continuous⟩

lemma vec_ne (l : domain i) : vector i l ≠ 0 :=
  fun h => ne_zero i (coord_one i l) (congrArg WithLp.ofLp h)

def scalar : C(domain i,ℂ) where
  toFun l := (↑‖vector i l‖ : ℂ)⁻¹
  continuous_toFun := by
    apply Continuous.inv₀ (by fun_prop)
    intro l
    exact_mod_cast norm_ne_zero_iff.mpr (vec_ne i l)

lemma norm_scale (l : domain i) : ‖scalar i l • vector i l‖ = 1 := by
  simp [norm_smul,scalar,norm_ne_zero_iff.mpr (vec_ne i l)]

lemma scale_mem (l : domain i) : scalar i l • vector i l ∈ S ι := by
  simpa [S] using norm_scale i l

def localSection : C(domain i,S ι) where
  toFun l := ⟨scalar i l • vector i l,scale_mem i l⟩
  continuous_toFun := ((scalar i).continuous.smul (vector i).continuous).subtype_mk _

lemma projection (l : domain i) : proj ι (localSection i l) = l.val := by
  refine Eq.trans ?_ (congrArg Subtype.val (line_coord i l))
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨scalar i l,rfl⟩

lemma surjective (ι : Type) [Fintype ι] : Function.Surjective (proj ι) := by
  intro l
  obtain ⟨j,hj⟩ := exists_domain l
  exact ⟨localSection j ⟨l,hj⟩,projection j _⟩

theorem connected_S (ι : Type) [Fintype ι] [Nonempty ι] : PathConnectedSpace (S ι) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace]
  have := Fintype.card_pos (α := ι)
  omega

theorem connected_base (ι : Type) [Fintype ι] [Nonempty ι] : PathConnectedSpace (Lines ι) := by
  let := connected_S ι
  exact (surjective ι).pathConnectedSpace (proj ι).continuous

def representative (l : Lines ι) : S ι := (surjective ι l).choose

lemma proj_rep (l : Lines ι) : proj ι (representative l) = l := (surjective ι l).choose_spec

open Classical in
def sectionAt (l : Lines ι) : S ι :=
  if h : l ∈ domain i then localSection i ⟨l,h⟩ else representative l

lemma proj_sectionAt (l : Lines ι) : proj ι (sectionAt i l) = l := by
  rw [sectionAt]
  split
  · exact projection i _
  · exact proj_rep _

lemma continuous_sectionAt : ContinuousOn (sectionAt i) (domain i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (domain i).domRestrict (sectionAt i) = localSection i := by
    funext l
    exact dite_eq_left l.property
  rw [he]
  exact (localSection i).continuous

lemma angle_norm {v w : S ι} (h : proj ι w = proj ι v) :
    ‖inner ℂ v.val w.val‖ = 1 := by
  obtain ⟨c,rfl⟩ := act_transitive h
  rw [inner_act,norm_T]

open Classical in
def angle (v w : S ι) : T :=
  if h : proj ι w = proj ι v then
    ⟨inner ℂ v.val w.val,by simpa using angle_norm h⟩
  else identity

lemma angle_val {v w : S ι} (h : proj ι w = proj ι v) :
    (angle v w).val = inner ℂ v.val w.val := by rw [angle,dite_eq_left h]

lemma angle_act (v : S ι) (c : T) : angle v (act c v) = c :=
  Subtype.ext ((angle_val (act_proj c v)).trans (inner_act c v))

lemma act_angle {v w : S ι} (h : proj ι w = proj ι v) : act (angle v w) v = w := by
  obtain ⟨c,rfl⟩ := act_transitive h
  rw [angle_act]

lemma continuous_angle {A : Type*} [TopologicalSpace A] {v w : A → S ι}
    (hv : Continuous v) (hw : Continuous w) (h : ∀ a, proj ι (w a) = proj ι (v a)) :
    Continuous (fun a => angle (v a) (w a)) := by
  have hh : Continuous fun a => (angle (v a) (w a)).val := by
    simp_rw [angle_val (h _)]
    exact (continuous_subtypeVal.comp hv).inner (continuous_subtypeVal.comp hw)
  exact hh.subtype_mk _

end Monodromy.Projective.PU.Hopf
