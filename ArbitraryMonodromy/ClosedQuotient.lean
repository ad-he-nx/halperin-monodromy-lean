module

public import ArbitraryMonodromy.ClosedGeometric

@[expose] public section

/-! The zero-differential algebra of the homogeneous components of the quotient. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable (w : ι → ℕ) (I : Ideal (MvPolynomial ι ℚ))

abbrev Piece (n : ℕ) := (piece (weights w) I n : Type)

def ofPoly (n : ℕ) : Poly w n →ₗ[ℚ] Piece w I n :=
  ((Ideal.Quotient.mkₐ ℚ I).toLinearMap.comp (weightedHomogeneousSubmodule ℚ w n).subtype).codRestrict _
    (fun p => mem_piece.mpr ⟨p.val,homogeneous p,rfl⟩)

lemma ofPoly_onto (n : ℕ) : Function.Surjective (ofPoly w I n) := by
  intro x
  obtain ⟨p,hp,he⟩ := mem_piece.mp x.property
  exact ⟨⟨p,integral.mpr hp⟩,Subtype.ext he⟩

def pmul (e : i+j=n) : Piece w I i →ₗ[ℚ] Piece w I j →ₗ[ℚ] Piece w I n :=
  LinearMap.mk₂ ℚ (fun x y => ⟨x.val * y.val,by
    obtain ⟨p,rfl⟩ := ofPoly_onto w I i x
    obtain ⟨q,rfl⟩ := ofPoly_onto w I j y
    exact mem_piece.mpr ⟨_,homogeneous (product w e p q),map_mul (Ideal.Quotient.mk I) _ _⟩⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

variable {w} (hw : ∀ a, Even (w a))

def quotient : DGA ℚ where
  obj n := ModuleCat.of ℚ (Piece w I n)
  d _ := 0
  dd _ _ := rfl
  unit := ofPoly w I 0 ⟨1,isWeightedHomogeneous_one ℚ w⟩
  closed := rfl
  mul _ _ _ e := pmul w I e
  one_mul _ x := Subtype.ext (one_mul x.val)
  mul_one _ x := Subtype.ext (mul_one x.val)
  comm i j x y := by
    obtain ⟨p,rfl⟩ := ofPoly_onto w I i x
    rcases parity hw (p := p.val) (n := i) p.property with hi|hx
    · rw [(hi.mul_right j).neg_one_pow,one_smul]
      exact Subtype.ext (mul_comm _ _)
    · rw [show p = 0 from Subtype.ext hx,map_zero,LinearMap.map_zero₂,map_zero,smul_zero]
  assoc _ _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz _ _ x y := by rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,
    LinearMap.map_zero₂,map_zero,smul_zero,add_zero]

def reduce : (free hw).Hom (quotient I hw) where
  map := ofPoly w I
  map_d i _ := map_zero (ofPoly w I (i+1))
  map_unit := rfl
  map_mul _ _ _ _ p q := Subtype.ext (map_mul (Ideal.Quotient.mk I) p.val q.val)

lemma reduced : Presents (reduce I hw) I where
  onto n x := by
    obtain ⟨z,rfl⟩ := (quotient I hw).onto _ x
    obtain ⟨p,hp⟩ := ofPoly_onto w I n z.val
    exact ⟨p,congrArg ((quotient I hw).toH n) (Subtype.ext hp)⟩
  exact_ideal {n} p := by
    let z := image (reduce I hw) n p
    have hz : z = 0 ↔ p.val ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun h => congrArg (fun x : (quotient I hw).Z n => (x.val : Piece w I n).val) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    change (quotient I hw).toH n z = 0 ↔ _
    rw [← hz,← LinearMap.mem_ker,DGA.kernel]
    cases n with
    | zero => rw [DGA.boundaries,Submodule.mem_bot]
    | succ i =>
      rw [DGA.boundaries,LinearMap.mem_range]
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨0,h.symm⟩⟩

end Monodromy.PL.Closed

