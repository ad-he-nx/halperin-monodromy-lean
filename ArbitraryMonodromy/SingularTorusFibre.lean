module

public import ArbitraryMonodromy.SingularTorus

@[expose] public section

/-! The fibre over zero is homeomorphic to the original space, without
a separation or compactness requirement on that space. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open Fib Set
universe u
variable {Z : Type u} [TopologicalSpace Z] (φ : Z ≃ₜ Z)

def sectionZero : C(Z,fibre (proj φ) 0) where
  toFun z := ⟨mk φ (0,z),AddCircle.coe_zero _⟩
  continuous_toFun := ((quotient_map φ).continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

lemma sectionZero_bijective : Function.Bijective (sectionZero φ) := by
  constructor
  · intro x y he
    obtain ⟨j,hj⟩ := (mk_eq φ).mp (congrArg Subtype.val he)
    have h : (0:ℝ) - j = 0 := congrArg Prod.fst hj
    have e : j = 0 := by exact_mod_cast (sub_eq_zero.mp h).symm
    rw [e,deck_zero] at hj
    exact congrArg Prod.snd hj
  · rintro ⟨p,hp⟩
    obtain ⟨⟨t,z⟩,rfl⟩ := (quotient_map φ).surjective p
    obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := t)).mp hp
    have he : (j:ℝ) = t := by simpa using hj
    refine ⟨(φ^j) z,Subtype.ext ((mk_eq φ).mpr ?_).symm⟩
    exact ⟨j,Prod.ext (sub_eq_zero.mpr he.symm) rfl⟩

lemma sectionZero_open : IsOpenMap (sectionZero φ) := by
  intro U hU
  let V := Ioo (-1:ℝ) 1 ×ˢ U
  have he : sectionZero φ '' U = Subtype.val ⁻¹' (mk φ '' V) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(0,z),⟨⟨by norm_num,by norm_num⟩,hz⟩,rfl⟩
    · rintro ⟨⟨t,z⟩,⟨⟨ht,ht'⟩,hz⟩,e⟩
      have h : (t:Base) = 0 := (congrArg (proj φ) e).trans x.property
      obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
      have eq : (j:ℝ) = t := by simpa using hj
      change (-1:ℝ) < t at ht
      change t < 1 at ht'
      rw [← eq] at ht ht'
      have lo : -1 < j := by exact_mod_cast ht
      have hi : j < 1 := by exact_mod_cast ht'
      have hj₀ : j = 0 := by omega
      rw [hj₀,Int.cast_zero] at eq
      clear hj
      subst t
      exact ⟨z,hz,Subtype.ext e⟩
  rw [he]
  exact ((quotient_map φ).isOpenMap V (isOpen_Ioo.prod hU)).preimage continuous_subtypeVal

def identify : Z ≃ₜ fibre (proj φ) 0 :=
  (Equiv.ofBijective _ (sectionZero_bijective φ)).toHomeomorphOfContinuousOpen
    (sectionZero φ).continuous (sectionZero_open φ)

lemma identify_apply (z : Z) : (identify φ z).val = mk φ (0,z) := rfl

end Monodromy.Singular.MappingTorus
