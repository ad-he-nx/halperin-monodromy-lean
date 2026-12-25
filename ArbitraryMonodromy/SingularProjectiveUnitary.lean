module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! The projective unitary group as a compact Hausdorff quotient by
scalar unitary matrices. The standard block inclusion is faithful in
the projective quotient and identifies its image topologically. -/

noncomputable section
namespace Monodromy.Projective.PU
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev U (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ
abbrev Circle := unitary ℂ

def scalars (ι : Type) [Fintype ι] [DecidableEq ι] : Circle →* U ι where
  toFun z := ⟨z.val • (1 : Matrix ι ι ℂ),by
    obtain ⟨e,f⟩ := Unitary.mem_iff.mp z.property
    rw [Unitary.mem_iff,star_smul,star_one]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,e,f,one_smul,and_self]⟩
  map_one' := Subtype.ext (one_smul ℂ _)
  map_mul' z w := by
    apply Subtype.ext
    change (z.val * w.val) • (1 : Matrix ι ι ℂ) = (z.val • 1) * (w.val • 1)
    rw [smul_mul_assoc,one_mul,smul_smul]

lemma scalar_product (z : Circle) (u : U ι) :
    (scalars ι z * u).val = z.val • u.val := by
  change (z.val • (1 : Matrix ι ι ℂ)) * u.val = _
  rw [smul_mul_assoc,one_mul]

lemma scalar_comm (z : Circle) (u : U ι) : u * scalars ι z = scalars ι z * u := by
  apply Subtype.ext
  rw [scalar_product]
  change u.val * (z.val • (1 : Matrix ι ι ℂ)) = _
  rw [mul_smul_comm,mul_one]

instance normal (ι : Type) [Fintype ι] [DecidableEq ι] : (scalars ι).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨z,rfl⟩
  exact Subgroup.mem_center_iff.mpr fun u => scalar_comm z u

lemma continuous_scalars (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (scalars ι) :=
  (continuous_subtypeVal.smul continuous_const).subtype_mk _

instance closed (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsClosed ((scalars ι).range : Set (U ι)) :=
  (isCompact_range (continuous_scalars ι)).isClosed

abbrev GroupQuot (ι : Type) [Fintype ι] [DecidableEq ι] :=
  U ι ⧸ (scalars ι).range

abbrev proj (ι : Type) [Fintype ι] [DecidableEq ι] : U ι →* GroupQuot ι :=
  QuotientGroup.mk' _

@[simp] lemma proj_scalar (z : Circle) : proj ι (scalars ι z) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩

lemma proj_eq (u v : U ι) : proj ι u = proj ι v ↔ ∃ z, scalars ι z * u = v := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
    exact ⟨z,(scalar_comm z u).symm.trans (by rw [hz,mul_inv_cancel_left])⟩
  · rintro ⟨z,rfl⟩
    rw [map_mul,proj_scalar,one_mul]

def extend (ι : Type) [Fintype ι] [DecidableEq ι] : U ι →* U (Unit ⊕ ι) where
  toFun u := ⟨fromBlocks 1 0 0 u.val,by
    obtain ⟨e,f⟩ := Unitary.mem_iff.mp u.property
    rw [Unitary.mem_iff,star_eq_conjTranspose,fromBlocks_conjTranspose]
    rw [star_eq_conjTranspose] at e f
    simp [fromBlocks_multiply,e,f]⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' u v := by
    apply Subtype.ext
    change fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (u.val * v.val) =
      fromBlocks 1 0 0 u.val * fromBlocks 1 0 0 v.val
    simp [fromBlocks_multiply]

lemma continuous_extend (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (extend ι) :=
  (continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_subtypeVal).subtype_mk _

def block (ι : Type) [Fintype ι] [DecidableEq ι] : U ι →* GroupQuot (Unit ⊕ ι) :=
  (proj _).comp (extend ι)

lemma block_injective (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (block ι) := by
  intro u v e
  obtain ⟨z,hz⟩ := (proj_eq _ _).mp e
  have hw := congrArg Subtype.val hz
  rw [scalar_product] at hw
  change z.val • fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 u.val =
    fromBlocks 1 0 0 v.val at hw
  have h₀ := congrArg (fun A => A (Sum.inl ()) (Sum.inl ())) hw
  have h1 : z.val = 1 := by simpa using h₀
  rw [h1,one_smul] at hw
  exact Subtype.ext (congrArg Matrix.toBlocks₂₂ hw)

abbrev stabilizer (ι : Type) [Fintype ι] [DecidableEq ι] :
    Subgroup (GroupQuot (Unit ⊕ ι)) := (block ι).range

def iso (ι : Type) [Fintype ι] [DecidableEq ι] : U ι ≃* stabilizer ι :=
  MulEquiv.ofBijective (block ι).rangeRestrict
    ⟨fun _ _ h => block_injective ι (congrArg Subtype.val h),(block ι).rangeRestrict_surjective⟩

lemma iso_continuous (ι : Type) [Fintype ι] [DecidableEq ι] : Continuous (iso ι) :=
  (QuotientGroup.continuous_mk.comp (continuous_extend ι)).subtype_mk _

def homeo (ι : Type) [Fintype ι] [DecidableEq ι] : U ι ≃ₜ* stabilizer ι where
  toMulEquiv := iso ι
  continuous_toFun := iso_continuous ι
  continuous_invFun := (Continuous.homeoOfEquivCompactToT2
    (f := (iso ι).toEquiv) (iso_continuous ι)).continuous_invFun

end Monodromy.Projective.PU
