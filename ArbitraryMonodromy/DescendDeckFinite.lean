module

public import ArbitraryMonodromy.DescendDeckMean

@[expose] public section

/-! The number of independent periods is the dimension of the space
of rational characters. If no character survives on a quotient, that
quotient is torsion. This avoids finite generation assumptions on the
integral fundamental group. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LoopOps Module
open scoped nonZeroDivisors
variable {X : Type} [TopologicalSpace X] {b : X} {U : Subgroup (G b)} {a : G b}

lemma torsion_of_no_functional {J : Type} [Group J] (comm : ∀ a g : J, a*g = g*a)
    (h : ∀ f : Additive J →+ ℚ, f = 0) (g : J) : ∃ n : ℕ, 0 < n ∧ g^n = 1 := by
  let _ : CommGroup J := { (inferInstance : Group J) with mul_comm := comm }
  let t := TensorProduct.mk ℤ ℚ (Additive J) 1
  have he : t (Additive.ofMul g) = 0 := by
    apply (Basis.ofVectorSpace ℚ _).eval_injective
    apply LinearMap.ext
    intro f
    rw [Dual.eval_apply,Dual.eval_apply,map_zero]
    exact DFunLike.congr_fun (h (f.toAddMonoidHom.comp t.toAddMonoidHom)) _
  obtain ⟨e,he⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ t).mp he
  have hz : e.val • Additive.ofMul g = 0 := he
  refine ⟨e.val.natAbs,Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp e.property),?_⟩
  rcases Int.natAbs_eq e.val with h|h
  · rw [h,natCast_zsmul] at hz
    exact hz
  · rw [h,neg_smul,natCast_zsmul,neg_eq_zero] at hz
    exact hz

def chars (U : Subgroup (G b)) : Submodule ℚ (Scalar.Functional ℚ b) where
  carrier := {φ | ∀ g ∈ U, φ (Additive.ofMul g) = 0}
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} h k g hg := by rw [AddMonoidHom.add_apply,h g hg,k g hg,add_zero]
  smul_mem' r φ h g hg := by rw [AddMonoidHom.smul_apply,h g hg,smul_zero]

lemma coordinate_exists (h : chars U ≠ ⊥) : ∃ a : G b, Nonempty (Coordinate U a) := by
  obtain ⟨φ,hφ,nφ⟩ := (chars U).ne_bot_iff.mp h
  obtain ⟨g,hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra! h
    exact nφ (AddMonoidHom.ext h)
  refine ⟨g.toMul,⟨⟨(φ g)⁻¹ • φ,?_,?_⟩⟩⟩
  · exact (chars U).smul_mem _ hφ
  · exact inv_mul_cancel₀ hg

lemma Coordinate.lt (c : Coordinate U a) : chars (adjoin U a) < chars U := by
  refine lt_of_le_not_ge (fun _ h g hg => h g (le_adjoin U a hg)) ?_
  intro h
  have he : c.φ ∈ chars (adjoin U a) := h c.sub
  exact one_ne_zero (c.at_new.symm.trans (he a (mem_adjoin _ _)))

lemma no_functional [U.Normal] (h : chars U = ⊥) (f : Additive (G b ⧸ U) →+ ℚ) :
    f = 0 := by
  let φ := f.comp (MonoidHom.toAdditive (QuotientGroup.mk' U))
  have he : φ ∈ chars U := by
    intro a ha
    change f (Additive.ofMul (a : G b ⧸ U)) = 0
    rw [(QuotientGroup.eq_one_iff _).mpr ha]
    exact map_zero f
  rw [h,Submodule.mem_bot] at he
  apply AddMonoidHom.ext
  intro z
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective z.toMul
  change f (Additive.ofMul z.toMul) = 0
  rw [←hg]
  exact DFunLike.congr_fun he (Additive.ofMul g)

variable [PathConnectedSpace X] (hm : Mobile b)
include hm

theorem descent_of_no_chars (h : chars U = ⊥) : Descent U := by
  have := hm.normal U
  have ht := torsion_of_no_functional hm.qcomm (no_functional h)
  exact torsion_descent (Mean.make ℚ hm.qcomm ht) hm

theorem descent_of_finite [FiniteDimensional ℚ (Scalar.Functional ℚ b)]
    (U : Subgroup (G b)) : Descent U := by
  induction U using WellFounded.induction
    (measure (fun U : Subgroup (G b) => finrank ℚ (chars U))).wf with
  | h U ih =>
    by_cases h : chars U = ⊥
    · exact descent_of_no_chars hm h
    obtain ⟨a,⟨c⟩⟩ := coordinate_exists h
    exact remove hm c (ih _ (Submodule.finrank_lt_finrank_of_lt c.lt))

theorem descent [FiniteDimensional ℚ (Singular.H ℚ X 1)] (U : Subgroup (G b)) : Descent U := by
  have := (Scalar.degree_one ℚ b).finiteDimensional
  exact descent_of_finite hm U

end Monodromy.Singular.Deck
