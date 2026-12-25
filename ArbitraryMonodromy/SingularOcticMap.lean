module

public import ArbitraryMonodromy.SingularOctic

@[expose] public section

/-! The induced homeomorphism of the orbit space. The quotient is open
and closed, and all fourfold products of 2-torsion coordinates account
for the possible ramification. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology Set

instance continuous_action : ContinuousConstSMul G T := ⟨fun g => g.val.continuous⟩

lemma saturation (W : Set T) :
    q ⁻¹' (q '' W) = ⋃ g : G, (fun x => g • x) ⁻¹' W := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨g,rfl⟩ := (fibres _ _).mp he.symm
    exact mem_iUnion.mpr ⟨g,hy⟩
  · intro hx
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    exact ⟨g • x,hg,q_smul _ _⟩

lemma open_q : IsOpenMap q := by
  intro W hW
  rw [← quotient_map.isOpen_preimage,saturation]
  exact isOpen_iUnion fun g => hW.preimage (continuous_const_smul g)

lemma closed_q : IsClosedMap q := by
  intro W hW
  rw [← quotient_map.isClosed_preimage,saturation]
  exact isClosed_iUnion_of_finite fun g => hW.preimage (continuous_const_smul g)

lemma t1 : T1Space X := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := quotient_map.surjective y
  simpa only [image_singleton] using closed_q {x} isClosed_singleton

lemma commute_powers (n : ℕ) (x : T) : unit ((rot^n) x) = (rot^n) (unit x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply,Homeomorph.mul_apply,comm,ih]

lemma preserve {x y : T} : q (unit x) = q (unit y) ↔ q x = q y := by
  rw [q_eq,q_eq]
  simp_rw [← commute_powers,unit.injective.eq_iff]

def pell : X ≃ₜ X where
  toFun := Quotient.lift (fun x => q (unit x)) (fun _ _ h => preserve.mpr (Quotient.sound h))
  invFun := Quotient.lift (fun x => q (unit.symm x)) (by
    intro x y h
    apply preserve.mp
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    exact Quotient.sound h)
  left_inv x := by
    obtain ⟨x,rfl⟩ := quotient_map.surjective x
    change q (unit.symm (unit x)) = q x
    rw [Homeomorph.symm_apply_apply]
  right_inv x := by
    obtain ⟨x,rfl⟩ := quotient_map.surjective x
    change q (unit (unit.symm x)) = q x
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := quotient_map.continuous_iff.mpr (q.continuous.comp unit.continuous)
  continuous_invFun := quotient_map.continuous_iff.mpr (q.continuous.comp unit.symm.continuous)

lemma pell_q (x : T) : pell (q x) = q (unit x) := rfl

end Monodromy.Singular.Octic
