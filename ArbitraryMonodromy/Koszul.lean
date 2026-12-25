module

public import ArbitraryMonodromy.CupAction

@[expose] public section

/-! The two-generator Koszul complex of the example, decomposed by
exterior degree. Its augmentation to the cup algebra is exact. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

namespace Koszul
open Cup

/-- Differential on a u + b v with d u = rel₁, d v = rel₂. -/
def first : S × S →ₗ[ℚ] S where
  toFun z := z.1 * rel₁ + z.2 * rel₂
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' c x := by simp [smul_add]

/-- Differential on a u v. -/
def second : S →ₗ[ℚ] S × S where
  toFun a := (-(a * rel₂),a * rel₁)
  map_add' x y := by ext <;> simp [add_mul,add_comm]
  map_smul' c x := by simp

lemma first_apply (x : S × S) : first x = x.1*rel₁ + x.2*rel₂ := rfl
lemma second_apply (x : S) : second x = (-(x*rel₂),x*rel₁) := rfl

theorem top : Function.Injective second := by
  intro a b h
  have he : a*rel₁ = b*rel₁ := congrArg Prod.snd h
  exact mul_right_cancel₀ (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) he

theorem middle : Function.Exact second first := by
  rintro ⟨a,b⟩
  change a * rel₁ + b * rel₂ = 0 ↔ _
  constructor
  · intro e
    have mem : rel₂ * b ∈ cut ⊥ rel₁ := by
      rw [cut,sup_bot_eq,Ideal.mem_span_singleton]
      exact ⟨-a,by linear_combination e⟩
    have h := regular_tail.2.1 b mem
    rw [cut,sup_bot_eq,Ideal.mem_span_singleton] at h
    obtain ⟨z,rfl⟩ := h
    refine ⟨z,Prod.ext ?_ (mul_comm z rel₁)⟩
    change -(z*rel₂) = a
    apply mul_right_cancel₀ (show rel₁ ≠ 0 from mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    linear_combination -e
  · rintro ⟨z,h⟩
    have ha : -(z*rel₂) = a := congrArg Prod.fst h
    have hb : z*rel₁ = b := congrArg Prod.snd h
    rw [← ha,← hb]
    ring

theorem bottom : Function.Exact first evaluate := by
  intro a
  have e : evaluate a = 0 ↔ a ∈ ideal := by
    change quotientEquiv (q a) = 0 ↔ _
    rw [map_eq_zero_iff _ quotientEquiv.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have eq : ideal = Ideal.span {rel₁,rel₂} := by
    unfold ideal Ideal.ofList
    congr 1
    ext x
    simp [equations]
  rw [e,eq,Ideal.mem_span_pair]
  exact ⟨fun ⟨x,y,h⟩ => ⟨(x,y),h⟩,fun ⟨x,h⟩ => ⟨x.1,x.2,h⟩⟩

theorem onto : Function.Surjective evaluate := by
  intro x
  obtain ⟨a,ha⟩ := quotientEquiv.surjective x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨p,ha⟩

/-- The only nonzero homology of the complex by exterior degree. -/
def homology : (S ⧸ LinearMap.range first) ≃ₗ[ℚ] Cup := by
  have h : Function.Exact first evaluate.toLinearMap := bottom
  rw [← h.linearMap_ker_eq]
  exact evaluate.toLinearMap.quotKerEquivOfSurjective onto

theorem dimension : finrank ℚ (S ⧸ LinearMap.range first) = 4 :=
  homology.finrank_eq.trans Cup.dimension

end Koszul
end Monodromy.Pell
