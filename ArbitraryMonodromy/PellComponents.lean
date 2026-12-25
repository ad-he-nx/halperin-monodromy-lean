module

public import ArbitraryMonodromy.CupAction

@[expose] public section

/-! The degree-zero, degree-two and degree-four projections in the Pell algebra. -/

noncomputable section
namespace Monodromy.Pell.Cup

open MvPolynomial

lemma gr_ideal : GradedIdeal degree ideal := by
  have hh := (graded_bot (k := ℚ) degree).join (l := equations)
    (fun z hz => ⟨_, homogeneous z hz⟩)
  simpa [joinList,ideal] using hh

lemma comp_eval {f g : S} (e : evaluate f = evaluate g) (i : ℤ) :
    evaluate (component degree i f) = evaluate (component degree i g) := by
  have he : f-g ∈ ideal := by
    apply Ideal.Quotient.eq.mp
    apply quotientEquiv.injective
    exact e
  have h := gr_ideal he i
  rw [map_sub] at h
  exact sub_eq_zero.mp ((map_sub evaluate _ _).symm.trans (RingHom.mem_ker.mp (kills h)))

lemma comp_of {j : ℤ} {p : S} (h : IsWeightedHomogeneous degree p j) (i : ℤ) :
    evaluate (component degree i p) = if i = j then evaluate p else 0 := by
  split
  · next hi => subst i; rw [h.weightedHomogeneousComponent_same]
  · next hi => rw [h.weightedHomogeneousComponent_ne _ hi,map_zero]

lemma top_eval (r : ℚ) :
    evaluate (C r * (X false)^2) = r • fundamental := by
  rw [map_mul,← MvPolynomial.algebraMap_eq, AlgHom.commutes,← Algebra.smul_def]
  exact congrArg (r • ·) (show evaluate ((X false)^2) = fundamental by
    rw [map_pow,eval_X]
    exact (show (middle e)^2 = fundamental by rw [sq,product]; simp [q_apply,e]))

lemma top_weight (r : ℚ) :
    IsWeightedHomogeneous degree (C r * (X false : S)^2) 4 :=
  ((isWeightedHomogeneous_X (R := ℚ) degree false).pow 2).C_mul _

lemma coords (a : Cup) :
    a = a.c • (1 : Cup) + middle a.mid + a.top • fundamental := by
  ext <;> simp [scalar_def,add_def,middle,fundamental]

lemma components (i : ℤ) (a : Cup) (ha : a ∈ monodromy.grade i) :
    a = (if i=0 then a.c • (1:Cup) else 0) +
      (if i=2 then middle a.mid else 0) + (if i=4 then a.top • fundamental else 0) := by
  obtain ⟨p,hp,e⟩ := mem_grade.mp ha
  have hc : evaluate (C a.c) = a.c • (1:Cup) := by
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,Algebra.smul_def,mul_one]
  have he : evaluate p = evaluate (C a.c + form a.mid + C a.top * (X false)^2) := by
    rw [e,map_add,map_add,hc,form_eval,top_eval]
    exact coords a
  have h := comp_eval he i
  rw [hp.weightedHomogeneousComponent_same,e,map_add,map_add,map_add,map_add,
    comp_of (isWeightedHomogeneous_C _ _),comp_of (form_weight a.mid),
    comp_of (top_weight a.top),hc,form_eval,top_eval] at h
  exact h

lemma mem_low (r : ℚ) : r • (1:Cup) ∈ monodromy.grade 0 :=
  mem_grade.mpr ⟨C r,isWeightedHomogeneous_C _ _,by
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,Algebra.smul_def,mul_one]⟩

lemma mem_mid (v : V) : middle v ∈ monodromy.grade 2 :=
  mem_grade.mpr ⟨_,form_weight v,form_eval v⟩

lemma mem_top (r : ℚ) : r • fundamental ∈ monodromy.grade 4 :=
  mem_grade.mpr ⟨_,top_weight r,top_eval r⟩

end Monodromy.Pell.Cup

