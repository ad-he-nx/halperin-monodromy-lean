module

public import ArbitraryMonodromy.SingularOrbit
public import Mathlib.Topology.Algebra.Projectivization

@[expose] public section

/-! Complex projective space and its embedding into complex matrices
by the rank-one orthogonal projector of a line. -/

noncomputable section
namespace Monodromy.Projective.PU
open Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

abbrev Lines (ι : Type) := Projectivization ℂ (ι → ℂ)

def rankOne (v : ι → ℂ) : Matrix ι ι ℂ :=
  (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

lemma rankOne_smul (v : ι → ℂ) {z : ℂ} (hz : z ≠ 0) : rankOne (z • v) = rankOne v := by
  have hs : star z ≠ 0 := star_ne_zero.mpr hz
  simp only [rankOne,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_vecMulVec,vecMulVec_smul,smul_smul]
  congr 1
  field_simp

def projector (ι : Type) [Fintype ι] : Lines ι → Matrix ι ι ℂ :=
  Projectivization.lift (fun v => rankOne v.val) (by
    intro a b z h
    have hz : z ≠ 0 := fun e => a.property (h.trans (by rw [e,zero_smul]))
    rw [h,rankOne_smul _ hz])

lemma projector_mk (v : ι → ℂ) (hv : v ≠ 0) :
    projector ι (Projectivization.mk ℂ v hv) = rankOne v := rfl

lemma projector_continuous (ι : Type) [Fintype ι] : Continuous (projector ι) := by
  apply Projectivization.continuous_iff.mpr
  have hc : Continuous (fun v : {v : ι → ℂ // v ≠ 0} => v.val) := continuous_subtypeVal
  exact ((hc.star.dotProduct hc).inv₀ (fun v => mt dotProduct_star_self_eq_zero.mp v.property)).smul
    (hc.matrix_vecMulVec hc.star)

lemma rankOne_apply (v w : ι → ℂ) :
    rankOne v *ᵥ w = ((star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ w)) • v := by
  rw [rankOne,smul_mulVec,vecMulVec_mulVec]
  funext i
  change (star v ⬝ᵥ v)⁻¹ * (v i * (star v ⬝ᵥ w)) = ((star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ w)) * v i
  ring

lemma projector_injective (ι : Type) [Fintype ι] : Function.Injective (projector ι) := by
  intro l m
  induction l using Projectivization.ind with | h v hv =>
  induction m using Projectivization.ind with | h w hw =>
  intro e
  rw [projector_mk,projector_mk] at e
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨_,(rankOne_apply w v).symm.trans ?_⟩
  rw [← e,rankOne_apply,inv_mul_cancel₀ (mt dotProduct_star_self_eq_zero.mp hv),one_smul]

theorem lines_t2 (ι : Type) [Fintype ι] : T2Space (Lines ι) := by
  constructor
  intro x y h
  obtain ⟨u,v,hu,hv,hx,hy,e⟩ := t2_separation ((projector_injective ι).ne h)
  exact ⟨_,_,hu.preimage (projector_continuous ι),hv.preimage (projector_continuous ι),
    hx,hy,e.preimage _⟩

end Monodromy.Projective.PU
