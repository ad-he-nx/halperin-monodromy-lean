module

public import ArbitraryMonodromy.SingularTorus
public import Mathlib.Topology.Covering.Quotient

@[expose] public section

/-! A four-torus with the signed cyclic permutation action of order
eight. The automorphism induced by the unit 1 + √2 commutes with the
action and descends to a homeomorphism of the orbit space. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology

abbrev T := Fin 4 → Base

def rot : T ≃ₜ T where
  toFun x := ![x 1,x 2,x 3,-x 0]
  invFun x := ![-x 3,x 0,x 1,x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

lemma rot_apply (x : T) : rot x = ![x 1,x 2,x 3,-x 0] := rfl
lemma symm_apply (x : T) : rot.symm x = ![-x 3,x 0,x 1,x 2] := rfl

lemma rot_add (x y : T) : rot (x+y) = rot x + rot y := by
  ext i
  fin_cases i <;> simp [rot_apply,add_comm]

lemma rot_neg (x : T) : rot (-x) = -rot x := by
  ext i
  fin_cases i <;> simp [rot_apply]

lemma rot_four (x : T) : (rot ^ 4) x = -x := by
  ext i
  fin_cases i <;> rfl

lemma rot_eight : rot ^ 8 = 1 := by
  ext x i
  rw [show 8 = 4+4 from rfl,pow_add,Homeomorph.mul_apply,rot_four,rot_four,neg_neg]
  rfl

def unit : T ≃ₜ T where
  toFun x := x + rot x + rot.symm x
  invFun x := -x + rot x + rot.symm x
  left_inv x := by
    ext i
    fin_cases i <;> simp [rot_apply,symm_apply,Matrix.vecHead,Matrix.vecTail] <;> abel
  right_inv x := by
    ext i
    fin_cases i <;> simp [rot_apply,symm_apply,Matrix.vecHead,Matrix.vecTail] <;> abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma unit_apply (x : T) : unit x = x + rot x + rot.symm x := rfl
lemma unit_inv (x : T) : unit.symm x = -x + rot x + rot.symm x := rfl

lemma comm (x : T) : unit (rot x) = rot (unit x) := by
  rw [unit_apply,unit_apply,rot_add,rot_add,
    Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]

abbrev G := Subgroup.zpowers rot
abbrev X := Quotient (MulAction.orbitRel G T)

instance finite : Finite G :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨8,by decide,rot_eight⟩).finite_zpowers

instance proper : ProperlyDiscontinuousSMul G T :=
  ⟨fun _ _ => Set.toFinite _⟩

lemma powers (g : G) : ∃ n : ℕ, n < 8 ∧ rot ^ n = g.val := by
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp g.property
  refine ⟨(z%8).toNat,by omega,?_⟩
  rw [← hz,← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  have he : z%8 = z - (8:ℤ)*(z/8) := Int.emod_def z 8
  rw [he,zpow_sub,zpow_mul,show rot ^ (8:ℤ) = 1 from rot_eight,one_zpow,inv_one,mul_one]

def q : C(T,X) := ⟨Quotient.mk _,isQuotientMap_quotient_mk'.continuous⟩

lemma quotient_map : IsQuotientMap q := isQuotientMap_quotient_mk'

lemma fibres (x y : T) : q x = q y ↔ ∃ g : G, g • x = y := by
  rw [eq_comm]
  exact Quotient.eq

lemma q_eq {x y : T} : q x = q y ↔ ∃ n : ℕ, n < 8 ∧ (rot ^ n) x = y := by
  rw [fibres]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨n,h,e⟩ := powers g
    exact ⟨n,h,by rw [e]; rfl⟩
  · rintro ⟨n,_,rfl⟩
    exact ⟨⟨rot ^ n,pow_mem (Subgroup.mem_zpowers rot) _⟩,rfl⟩

lemma q_rot (x : T) : q (rot x) = q x := q_eq.mpr ⟨7,by decide,by
  rw [← Homeomorph.mul_apply,← pow_succ,rot_eight]; rfl⟩

lemma q_smul (g : G) (x : T) : q (g • x) = q x := ((fibres x _).mpr ⟨g,rfl⟩).symm

end Monodromy.Singular.Octic
