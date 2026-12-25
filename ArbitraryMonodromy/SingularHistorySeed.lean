module

public import ArbitraryMonodromy.SingularBridge

@[expose] public section

/-! The canonical history obtained by choosing a homotopy inverse.
The positive tail follows forward iterates exactly. On the negative
tail the paths realize the homotopy inverse law. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open ContinuousMap Bridge
open scoped unitInterval
universe u
variable {Z : Type u} [TopologicalSpace Z] (f : HomotopyEquiv Z Z)

def iterateMap (g : C(Z,Z)) : ℕ → C(Z,Z)
  | 0 => ContinuousMap.id Z
  | n+1 => g.comp (iterateMap g n)

def standard : ℤ → C(Z,Bridge f.toFun)
  | .ofNat n => (initial f.toFun).comp (iterateMap f.toFun n)
  | .negSucc n => (terminal f).comp (iterateMap f.invFun n)

lemma standard_next (j : ℤ) (z : Z) :
    q f.toFun (standard f j z) = p f.toFun (standard f (j+1) z) := by
  cases j with
  | ofNat n => rfl
  | negSucc n =>
    change q _ (terminal f (iterateMap f.invFun n z)) = _
    rw [terminal_q]
    cases n <;> rfl

def seed : C(Z,History f.toFun) where
  toFun z := ⟨fun j => standard f j z,fun j => standard_next f j z⟩
  continuous_toFun := (continuous_pi fun j => (standard f j).continuous).subtype_mk _

lemma eval_seed (z : Z) : eval f.toFun (seed f z) = z := rfl

abbrev Flow (j : ℤ) := Homotopy (piece f.toFun j) ((standard f j).comp (eval f.toFun))

lemma at_zero : ∃ K : Flow f 0, ∀ x, p f.toFun (K x) = eval f.toFun x.2 :=
  lift_p f.toFun (a := piece f.toFun 0) (b := (standard f 0).comp (eval f.toFun))
    (Homotopy.refl (eval f.toFun))

lemma forward {j k : ℤ} (hj : j+1 = k) (K : Flow f j) :
    ∃ L : Flow f k, ∀ x, p f.toFun (L x) = q f.toFun (K x) := by
  subst k
  exact lift_p f.toFun (a := piece f.toFun (j+1)) (b := (standard f (j+1)).comp (eval f.toFun)) (((Homotopy.refl (q f.toFun)).comp K).cast
    (ContinuousMap.ext (fun b => match_piece f.toFun b j))
    (ContinuousMap.ext (fun b => standard_next f j (eval f.toFun b))))

lemma backward {j k : ℤ} (hj : j+1 = k) (L : Flow f k) :
    ∃ K : Flow f j, ∀ x, q f.toFun (K x) = p f.toFun (L x) := by
  subst k
  exact lift_q f (a := piece f.toFun j) (b := (standard f j).comp (eval f.toFun)) (((Homotopy.refl (p f.toFun)).comp L).cast
    (ContinuousMap.ext (fun b => (match_piece f.toFun b j).symm))
    (ContinuousMap.ext (fun b => (standard_next f j (eval f.toFun b)).symm)))

def ascend : (n : ℕ) → Flow f (.ofNat n)
  | 0 => (at_zero f).choose
  | n+1 => (forward f rfl (ascend n)).choose

def descend : (n : ℕ) → Flow f (.negSucc n)
  | 0 => (backward f rfl (ascend f 0)).choose
  | n+1 => (backward f rfl (descend n)).choose

def flow : (j : ℤ) → Flow f j
  | .ofNat n => ascend f n
  | .negSucc n => descend f n

lemma flow_next (j : ℤ) (x : I × History f.toFun) :
    q f.toFun (flow f j x) = p f.toFun (flow f (j+1) x) := by
  cases j with
  | ofNat n => exact ((forward f rfl (ascend f n)).choose_spec x).symm
  | negSucc n =>
    cases n with
    | zero => exact (backward f (j := .negSucc 0) rfl (ascend f 0)).choose_spec x
    | succ n => exact (backward f (j := .negSucc (n+1)) rfl (descend f n)).choose_spec x

def retractHistory :
    Homotopy (ContinuousMap.id (History f.toFun)) ((seed f).comp (eval f.toFun)) where
  toFun x := ⟨fun j => flow f j x,fun j => flow_next f j x⟩
  continuous_toFun := (continuous_pi fun j => (flow f j).continuous).subtype_mk _
  map_zero_left b := Subtype.ext (funext fun j => (flow f j).apply_zero b)
  map_one_left b := Subtype.ext (funext fun j => (flow f j).apply_one b)

def evaluation : HomotopyEquiv (History f.toFun) Z where
  toFun := eval f.toFun
  invFun := seed f
  left_inv := ⟨(retractHistory f).symm⟩
  right_inv := Homotopic.refl _

end Monodromy.Singular.MappingTorus
