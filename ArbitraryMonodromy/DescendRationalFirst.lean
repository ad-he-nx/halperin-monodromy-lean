module

public import ArbitraryMonodromy.DescendTorsionHurewicz
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-! The first rationally nonzero degree. Lower homotopy groups may
be arbitrary torsion groups. Vanishing of lower rational cohomology
can be used in place of vanishing of the rational homotopy groups. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open scoped Topology TensorProduct nonZeroDivisors
variable {X : Type} [TopologicalSpace X] (x : X) {m n : ℕ}

def RationalBelow (x : X) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → Subsingleton (rationalGroup x i)

lemma RationalBelow.lower {x : X} (h : RationalBelow x n) (hm : m ≤ n) : RationalBelow x m :=
  fun i hi => h i (by omega)

lemma rational_zero (n : ℕ) (h : Subsingleton (rationalGroup x n)) (a : π_ (n+2) X x) :
    ∃ d : ℕ, 0 < d ∧ a^d = 1 := by
  let V := Additive (π_ (n+2) X x)
  let t := TensorProduct.mk ℤ ℚ V 1
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ t (m := Additive.ofMul a)).mp (h.elim _ _)
  have he : s.val • Additive.ofMul a = 0 := hs
  refine ⟨s.val.natAbs,Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.property),?_⟩
  apply Additive.ofMul.injective
  change s.val.natAbs • Additive.ofMul a = 0
  rcases Int.natAbs_eq s.val with hl|hr
  · rw [hl,natCast_zsmul] at he
    exact he
  · rw [hr,neg_smul,natCast_zsmul,neg_eq_zero] at he
    exact he

variable [SimplyConnectedSpace X]

lemma torsion_of_rational (h : RationalBelow x n) : TorsionBelow x (n+1) := by
  intro i hi a
  cases i with
  | zero => exact ⟨1,by omega,(connected_one x 0 (by omega)).elim _ _⟩
  | succ i => exact rational_zero x i (h i (by omega)) a

/-- Rational Hurewicz, in dual form, under rational connectivity. -/
def rational_first (n : ℕ) (h : RationalBelow x n) :
    H ℚ X (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  torsion_rational x n (torsion_of_rational x h)

theorem rational_vanish (h : RationalBelow x n) (i : ℕ) (hi : 0 < i) (hin : i < n+2) :
    Subsingleton (H ℚ X i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  exact torsion_vanish x ℚ j ((torsion_of_rational x h).lower (by omega))

theorem rational_iff (n : ℕ) :
    RationalBelow x n ↔ ∀ i : ℕ, i < n → Subsingleton (H ℚ X (i+2)) := by
  constructor
  · intro h i hi
    exact rational_vanish x h _ (by omega) (by omega)
  · intro h
    induction n with
    | zero => exact fun i hi => by omega
    | succ n ih =>
      have hr := ih (fun i hi => h i (by omega))
      intro i hi
      by_cases e : i < n
      · exact hr i e
      obtain rfl : i = n := by omega
      have := h i (by omega)
      have hd := (rational_first x i hr).symm.injective.subsingleton
      refine ⟨fun a b => sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp ?_)⟩
      intro φ
      rw [hd.elim φ 0]
      rfl

def first_of_vanishing (n : ℕ) (h : ∀ i : ℕ, i < n → Subsingleton (H ℚ X (i+2))) :
    H ℚ X (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  rational_first x n ((rational_iff x n).mpr h)

theorem rational_rank (n : ℕ) (h : RationalBelow x n) :
    Module.finrank ℚ (H ℚ X (n+2)) = Module.finrank ℚ (rationalGroup x n) :=
  (rational_first x n h).finrank_eq.trans Subspace.dual_finrank_eq

theorem rational_finite (n : ℕ) (h : RationalBelow x n) :
    FiniteDimensional ℚ (H ℚ X (n+2)) ↔ FiniteDimensional ℚ (rationalGroup x n) := by
  let e := rational_first x n h
  constructor
  · intro h'
    exact (Module.finite_dual_iff ℚ).mp (Module.Finite.of_surjective _ e.surjective)
  · intro h'
    exact Module.Finite.of_surjective _ e.symm.surjective

end Monodromy.Singular.Hurewicz
