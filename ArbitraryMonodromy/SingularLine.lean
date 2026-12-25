module

public import ArbitraryMonodromy.SingularProjectiveUnitary

@[expose] public section

/-! Block description of the stabilizer of the first complex coordinate
line in the projective unitary group. The line condition is just vanishing
of the lower-left block. Unitarity forces the other off-diagonal block
to vanish as well. -/

noncomputable section
namespace Monodromy.Projective.PU
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma preserves_off_diagonal (a : Matrix Unit Unit ℂ) (b : Matrix Unit ι ℂ)
    (d : Matrix ι ι ℂ) (h : fromBlocks a b 0 d ∈ U (Unit ⊕ ι)) :
    a ∈ U Unit ∧ b = 0 ∧ d ∈ U ι := by
  have e := (Unitary.mem_iff.mp h).1
  rw [star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply] at e
  simp only [conjTranspose_zero,Matrix.zero_mul,add_zero] at e
  rw [← fromBlocks_one] at e
  have ea : star a * a = 1 := congrArg Matrix.toBlocks₁₁ e
  have eb : star a * b = 0 := congrArg Matrix.toBlocks₁₂ e
  have e' : a * star a = 1 := mul_eq_one_comm.mp ea
  have hb : b = 0 := by
    rw [← Matrix.one_mul b,← e',Matrix.mul_assoc,eb,Matrix.mul_zero]
  subst b
  simp only [conjTranspose_zero,Matrix.zero_mul,zero_add] at e
  have ed : star d * d = 1 := congrArg Matrix.toBlocks₂₂ e
  exact ⟨Unitary.mem_iff.mpr ⟨ea,e'⟩,rfl,Unitary.mem_iff.mpr ⟨ed,mul_eq_one_comm.mp ed⟩⟩

lemma one_by_one (a : U Unit) : ∃ z : Circle, a.val = z.val • (1 : Matrix Unit Unit ℂ) := by
  have h : star (a.val () ()) * a.val () () = 1 := by
    have e := congrArg (fun m => m () ()) (Unitary.mem_iff.mp a.property).1
    simpa [star_eq_conjTranspose,Matrix.mul_apply] using e
  refine ⟨⟨a.val () (),Unitary.mem_iff.mpr ⟨h,mul_eq_one_comm.mp h⟩⟩,?_⟩
  ext i j
  cases i; cases j
  simp

def splitUnitary (z : Circle) (d : U ι) : U (Unit ⊕ ι) :=
  scalars _ z * extend ι (scalars _ z⁻¹ * d)

lemma split_val (z : Circle) (d : U ι) :
    (splitUnitary z d).val = fromBlocks (z.val • (1 : Matrix Unit Unit ℂ)) 0 0 d.val := by
  rw [splitUnitary,scalar_product]
  change z.val • fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (scalars _ z⁻¹ * d).val = _
  rw [fromBlocks_smul,smul_zero,smul_zero,scalar_product,smul_smul]
  have e : z.val * (z⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel z)
  rw [e,one_smul]

lemma split_proj (z : Circle) (d : U ι) :
    proj _ (splitUnitary z d) = block ι (scalars _ z⁻¹ * d) := by
  rw [splitUnitary,map_mul,proj_scalar,one_mul]
  rfl

/-- The first coordinate line is invariant, expressed in block coordinates. -/
def fixesLine (u : U (Unit ⊕ ι)) : Prop := u.val.toBlocks₂₁ = 0

lemma fixesLine_iff (u : U (Unit ⊕ ι)) :
    fixesLine u ↔ ∀ i : ι, u.val (Sum.inr i) (Sum.inl ()) = 0 := by
  constructor
  · intro h i
    exact congrArg (fun a : Matrix ι Unit ℂ => a i ()) h
  · intro h
    apply Matrix.ext
    intro i j
    cases j
    exact h i

lemma decomposition (u : U (Unit ⊕ ι)) (hu : fixesLine u) :
    ∃ (z : Circle) (d : U ι), u = splitUnitary z d := by
  have h₀ : u.val.toBlocks₂₁ = 0 := hu
  have e := fromBlocks_toBlocks u.val
  rw [h₀] at e
  obtain ⟨ha,hb,hd⟩ := preserves_off_diagonal _ _ _ (e.symm ▸ u.property)
  obtain ⟨z,hz⟩ := one_by_one ⟨_,ha⟩
  refine ⟨z,⟨_,hd⟩,Subtype.ext ?_⟩
  rw [split_val,← hz]
  rw [hb] at e
  exact e.symm

theorem mem_stabilizer (u : U (Unit ⊕ ι)) :
    proj _ u ∈ stabilizer ι ↔ fixesLine u := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨z,hz⟩ := (proj_eq (extend ι d) u).mp hd
    subst u
    unfold fixesLine
    rw [scalar_product]
    change (z.val • fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 d.val).toBlocks₂₁ = _
    rw [fromBlocks_smul,smul_zero,smul_zero]
    rfl
  · intro h
    obtain ⟨z,d,rfl⟩ := decomposition u h
    exact ⟨_,(split_proj z d).symm⟩

end Monodromy.Projective.PU
