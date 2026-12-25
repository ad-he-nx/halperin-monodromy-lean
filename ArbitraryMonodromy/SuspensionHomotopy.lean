module

public import ArbitraryMonodromy.Suspension

@[expose] public section

/-! Continuous sliding in bands of the suspension, with control at both poles. -/

noncomputable section
namespace Monodromy.Singular.Suspension
open Topology Set
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]

def mix (s t r : I) : I :=
  ⟨(1-(s:ℝ))*t + s*r,by
    obtain ⟨hs,hs'⟩ := s.property
    obtain ⟨ht,ht'⟩ := t.property
    obtain ⟨hr,hr'⟩ := r.property
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ht) (mul_nonneg hs hr)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht'),
        mul_nonneg hs (sub_nonneg.mpr hr')]⟩

lemma mix_zero (t r : I) : mix 0 t r = t := Subtype.ext (by simp [mix])
lemma mix_one (t r : I) : mix 1 t r = r := Subtype.ext (by simp [mix])
lemma mix_self (s t : I) : mix s t t = t := Subtype.ext (by dsimp [mix]; ring)

lemma mix_ne_zero (s : I) {t r : I} (ht : t ≠ 0) (hr : r ≠ 0) : mix s t r ≠ 0 := by
  have ht' : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
  have hr' : 0 < (r:ℝ) := lt_of_le_of_ne r.property.1 (fun e => hr (Subtype.ext e.symm))
  intro e
  have h : (1-(s:ℝ))*t + s*r = 0 := congrArg Subtype.val e
  rcases s.property.1.eq_or_lt with he|he
  · rw [← he] at h; linarith
  · linarith [mul_nonneg (sub_nonneg.mpr s.property.2) ht'.le, mul_pos he hr']

lemma mix_ne_one (s : I) {t r : I} (ht : t ≠ 1) (hr : r ≠ 1) : mix s t r ≠ 1 := by
  have ht' : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
  have hr' : (r:ℝ) < 1 := lt_of_le_of_ne r.property.2 (fun e => hr (Subtype.ext e))
  intro e
  have h : (1-(s:ℝ))*t + s*r = 1 := congrArg Subtype.val e
  rcases s.property.1.eq_or_lt with he|he
  · rw [← he] at h; linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr ht'.le),
      mul_pos he (sub_pos.mpr hr')]

variable {P : I → Prop} {r : I}

structure Admissible (P : I → Prop) (r : I) : Prop where
  open_set : IsOpen {t | P t}
  stable : ∀ s t, P t → P (mix s t r)
  left : P 0 → r = 0
  right : P 1 → r = 1

abbrev band (X : Type) [TopologicalSpace X] (P : I → Prop) :=
  {a : Space X | P (height a)}

variable (h : Admissible P r)

def slide (p : I × band X P) : band X P :=
  ⟨q (mix p.1 (height p.2.val) r,(rep p.2.val).2),h.stable _ _ p.2.property⟩

lemma slide_q (s : I) (a : I × X) (ha : q a ∈ band X P) :
    (slide h (s,⟨q a,ha⟩)).val = q (mix s a.1 r,a.2) := by
  apply eq.mpr
  refine ⟨rfl,?_⟩
  have he := (eq.mp (rep_q (q a))).2
  rw [rep_height,height_q] at he
  change P a.1 at ha
  change mix s a.1 r = 0 ∨ mix s a.1 r = 1 ∨ _
  rcases he with e|e|e
  · rw [e] at ha
    left; rw [e,h.left ha,mix_self]
  · rw [e] at ha
    right; left; rw [e,h.right ha,mix_self]
  · exact .inr (.inr e)

lemma slide_continuous : Continuous (slide (X := X) h) := by
  have ho : IsOpen (band X P) := h.open_set.preimage continuous_height
  apply (restriction _ ho).continuous_lift_prod_right
  apply continuous_induced_rng.mpr
  change Continuous fun p : I × above (band X P) => (slide h (p.1,withinSet _ p.2)).val
  have he (p : I × above (band X P)) :
      (slide h (p.1,withinSet _ p.2)).val = q (mix p.1 p.2.val.1 r,p.2.val.2) :=
    slide_q h _ _ _
  simp_rw [he]
  apply quotient.continuous.comp
  unfold mix
  fun_prop

def hom : (ContinuousMap.id (band X P)).Homotopy
    (⟨fun a => slide h (1,a), (slide_continuous h).comp
      (continuous_const.prodMk continuous_id)⟩ : C(band X P,band X P)) where
  toFun := slide h
  continuous_toFun := slide_continuous h
  map_zero_left a := by
    apply Subtype.ext
    change q (mix 0 (height a.val) r, (rep a.val).2) = a.val
    rw [mix_zero,← rep_height]
    exact rep_q _
  map_one_left _ := rfl

end Monodromy.Singular.Suspension

