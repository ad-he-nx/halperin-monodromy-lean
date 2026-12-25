module

public import ArbitraryMonodromy.ClosedPolynomial

@[expose] public section

/-! The free algebra on closed generators of even degrees. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

def free (hw : ∀ a, Even (w a)) : DGA ℚ where
  obj n := ModuleCat.of ℚ (Poly w n)
  d _ := 0
  dd _ _ := rfl
  unit := ⟨1,isWeightedHomogeneous_one ℚ w⟩
  closed := rfl
  mul _ _ _ e := product w e
  one_mul _ x := Subtype.ext (one_mul x.val)
  mul_one _ x := Subtype.ext (mul_one x.val)
  comm i j x y := by
    rcases parity hw (p := x.val) (n := i) x.property with hi|hx
    · rw [(hi.mul_right j).neg_one_pow,one_smul]
      exact Subtype.ext (mul_comm x.val y.val)
    · rw [show x = 0 from Subtype.ext hx,LinearMap.map_zero₂,map_zero,smul_zero]
  assoc _ _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz _ _ x y := by rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,
    LinearMap.map_zero₂,map_zero,smul_zero,add_zero]

def variableOf (w : ι → ℕ) (a : ι) : Poly w (w a) := ⟨X a,isWeightedHomogeneous_X ℚ w a⟩

variable (A : DGA ℚ)

lemma central (hn : Even n) (x : F A n) : embed A n x ∈ Subalgebra.center ℚ (Total A) := by
  apply Subalgebra.mem_center_iff.mpr
  intro b
  induction b using DirectSum.induction_on with
  | zero => rw [zero_mul,mul_zero]
  | add b c hb hc => rw [add_mul,mul_add,hb,hc]
  | of i y =>
    change embed A i y * embed A n x = embed A n x * embed A i y
    rw [embed_mul A rfl,embed_mul A (Nat.add_comm n i)]
    apply congrArg
    apply Subtype.ext
    rw [A.cycles_val,A.cycles_val,A.comm,(hn.mul_left i).neg_one_pow,one_smul]

variable (hw : ∀ a, Even (w a)) (x : ∀ a, F A (w a))

def evaluate : S →ₐ[ℚ] Total A :=
  (Subalgebra.center ℚ (Total A)).val.comp
    (aeval fun a => (⟨embed A _ (x a),central A (hw a) (x a)⟩ : Subalgebra.center ℚ (Total A)))

lemma evaluate_X (a : ι) : evaluate A hw x (X a) = embed A _ (x a) := by
  rw [evaluate,AlgHom.comp_apply,aeval_X]
  rfl

theorem graded (p : S) (hp : IsWeightedHomogeneous w p n) :
    ∃ z, evaluate A hw x p = embed A n z := by
  refine polynomial_induction w (fun n p _ => ∃ z, evaluate A hw x p = embed A n z)
    ?_ ?_ ?_ ?_ ?_ p hp
  · intro r _
    refine ⟨r • one A,?_⟩
    rw [← algebraMap_eq,(evaluate A hw x).commutes]
    rfl
  · exact fun a _ => ⟨x a,evaluate_X A hw x _⟩
  · exact fun n _ => ⟨0,by rw [map_zero,map_zero]⟩
  · rintro n p q _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  · rintro i j p q _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨A.cycles _ _ _ rfl a b,by rw [map_mul,ha,hb,embed_mul A rfl]⟩

end Monodromy.PL.Closed

