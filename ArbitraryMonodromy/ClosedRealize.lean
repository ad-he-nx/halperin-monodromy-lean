module

public import ArbitraryMonodromy.ClosedFree

@[expose] public section

/-! Evaluation into a commutative differential graded algebra at arbitrary closed forms. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable (A : DGA ℚ) (hw : ∀ a, Even (w a)) (x : ∀ a, F A (w a))

def lift (n : ℕ) : Poly w n →ₗ[ℚ] F A n where
  toFun p := (graded A hw x p.val (n := n) p.property).choose
  map_add' p q := by
    apply embed_inj A n
    rw [← (graded A hw x (p+q).val (n := n) (p+q).property).choose_spec,map_add,
      ← (graded A hw x p.val (n := n) p.property).choose_spec,
      ← (graded A hw x q.val (n := n) q.property).choose_spec]
    exact map_add (evaluate A hw x) p.val q.val
  map_smul' r p := by
    apply embed_inj A n
    change _ = embed A n (r • _)
    rw [← (graded A hw x (r • p).val (n := n) (r • p).property).choose_spec,map_smul,
      ← (graded A hw x p.val (n := n) p.property).choose_spec]
    exact map_smul (evaluate A hw x) r p.val

lemma lift_spec (p : Poly w n) :
    embed A n (lift A hw x n p) = evaluate A hw x p.val :=
  (graded A hw x p.val (n := n) p.property).choose_spec.symm

def realize : (free hw).Hom A where
  map n := (A.Z n).subtype.comp (lift A hw x n)
  map_d i a := by
    change (A.Z (i+1)).subtype (lift A hw x (i+1) 0) = A.d i (lift A hw x i a).val
    rw [map_zero,map_zero]
    exact (A.closed_of_mem _).symm
  map_unit := by
    suffices lift A hw x 0 (free hw).unit = one A from congrArg Subtype.val this
    apply embed_inj A 0
    erw [lift_spec]
    exact map_one (evaluate A hw x)
  map_mul i j n e p q := by
    suffices lift A hw x n (product w e p q) =
      A.cycles _ _ _ e (lift A hw x i p) (lift A hw x j q) from congrArg Subtype.val this
    apply embed_inj A n
    erw [← embed_mul A e,lift_spec,lift_spec,lift_spec]
    exact map_mul (evaluate A hw x) p.val q.val

lemma realize_X (a : ι) :
    (realize A hw x).map (w a) (variableOf w a) = (x a).val := by
  suffices lift A hw x _ (variableOf w a) = x a from congrArg Subtype.val this
  apply embed_inj A _
  rw [lift_spec]
  exact evaluate_X A hw x a

end Monodromy.PL.Closed

