module

public import ArbitraryMonodromy.CupQuotient

@[expose] public section

/-! Extend the integral isometry to all three pieces and verify that
the action is a graded action on the displayed complete intersection. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

namespace Cup

def action : Representation ℚ Z Cup where
  toFun g := {
    toFun a := ⟨a.c,ρ g a.mid,a.top⟩
    map_add' a b := by simp [add_def]
    map_smul' c a := by simp [scalar_def]
  }
  map_one' := by
    apply LinearMap.ext
    intro a
    change Cup.mk a.c (ρ 1 a.mid) a.top = a
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro a
    change Cup.mk a.c (ρ (g*h) a.mid) a.top = ⟨a.c,ρ g (ρ h a.mid),a.top⟩
    rw [map_mul,mul_apply_eq_comp]

lemma action_apply (g : Z) (a : Cup) : action g a = ⟨a.c,ρ g a.mid,a.top⟩ := rfl
lemma action_mul (g : Z) (a b : Cup) : action g (a*b) = action g a * action g b := by
  simp only [action_apply,mul_def,map_add,map_smul,isometry]

def form (v : V) : S := C v.1 * X false + C v.2 * X true

lemma form_eval (v : V) : evaluate (form v) = middle v := by
  simp only [form,map_add,map_mul,eval_C,eval_X]
  ext <;> simp [vectors,middle,mul_def,add_def,e,f]

lemma form_weight (v : V) : IsWeightedHomogeneous degree (form v) 2 :=
  ((isWeightedHomogeneous_X _ _ false).C_mul _).add ((isWeightedHomogeneous_X _ _ true).C_mul _)

def substitute (g : Z) : S →ₐ[ℚ] S := aeval fun i => form (ρ g (vectors i))

lemma substitute_eval (g : Z) (u : S) :
    evaluate (substitute g u) = action g (evaluate u) := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    rw [substitute,aeval_C,eval_C,action_apply]
    simp [const_def]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,action_mul,ha,substitute,aeval_X,form_eval,eval_X]
    rfl

def grading (d : ℤ) := (piece degree ideal d).comap quotientEquiv.symm.toLinearMap

lemma mem_grade {d : ℤ} {a : Cup} :
    a ∈ grading d ↔ ∃ z, IsWeightedHomogeneous degree z d ∧ evaluate z = a := by
  change quotientEquiv.symm a ∈ piece degree ideal d ↔ _
  rw [mem_piece]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  exact quotientEquiv.eq_symm_apply

lemma stable (g : Z) (d : ℤ) (a : Cup) (ha : a ∈ grading d) : action g a ∈ grading d := by
  obtain ⟨u,hu,rfl⟩ := mem_grade.mp ha
  exact mem_grade.mpr ⟨substitute g u,Elimination.homogeneous_map (substitute g)
    (fun i => by rw [substitute,aeval_X]; exact form_weight _) hu,substitute_eval g u⟩

def monodromy : GradedAction ℚ Z Cup := ⟨action,grading,action_mul,stable⟩

theorem weighted : WeightedCI monodromy.grade := by
  refine ⟨inferInstance,Bool,inferInstance,degree,equations,fun _ => (by decide : (0 : ℤ) < 2),
    fun u hu => ⟨4,homogeneous u hu⟩,regular,by decide,⟨⟨quotientEquiv.symm,fun _ _ => Iff.rfl⟩⟩⟩

theorem even (d : ℤ) (hd : Odd d) : monodromy.grade d = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_grade.mp ha
  have he : z = 0 := by
    ext m
    change z.coeff m = 0
    by_contra hn
    have hm := hz hn
    have ev : Even (Finsupp.weight degree m) := by
      rw [Finsupp.weight_apply,Finsupp.sum]
      apply Finset.even_sum
      intro i _
      rw [nsmul_eq_mul]
      exact (show Even (degree i) from ⟨1,rfl⟩).mul_left _
    rw [hm,Int.even_iff] at ev
    rw [Int.odd_iff] at hd
    omega
  rw [he,map_zero]

lemma on_middle (g : Z) (x : V) : monodromy.rep g (middle x) = middle (ρ g x) := rfl

lemma infinite (n : ℕ) (hn : 0 < n) : monodromy.rep gen ^ n ≠ 1 := by
  intro eq
  apply infinite_order n hn
  ext x
  all_goals
    have he (m : ℕ) : (monodromy.rep gen ^ m) (middle x) = middle ((M ^ m) x) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,on_middle,gen_apply]
    have h := he n
    rw [eq,one_apply_eq_self] at h
    first | exact congrArg (fun a : Cup => a.mid.1) h.symm | exact congrArg (fun a : Cup => a.mid.2) h.symm

/-- The example with arbitrary coefficient systems and the same page
hypotheses as the general theorem. -/
theorem collapse {E : Pages.Family.{0,_,0} ℚ (Rep.{0} ℚ Z)} {C : Serre.Base.{0,0,0} ℚ Z}
    (I : Serre.Identification monodromy E C) (cups : Serre.Pairings I) : Pages.Collapse E :=
  Serre.theorem_one I cups weighted even

end Cup
end Monodromy.Pell
