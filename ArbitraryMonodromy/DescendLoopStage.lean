module

public import ArbitraryMonodromy.DescendDegreeOne
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

/-! The n-fold loop space in the cubical model. Separating one coordinate
identifies its fundamental group with the next homotopy group. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open CategoryTheory
open scoped Topology
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]

def functionalCongr (k : Type u) [Field k] {G K : Type v} [Group G] [Group K] (e : G ≃* K) :
    (Additive K →+ k) ≃ₗ[k] (Additive G →+ k) where
  toFun x := x.comp (MulEquiv.toAdditive e).toAddMonoidHom
  invFun x := x.comp (MulEquiv.toAdditive e).symm.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext a; exact congrArg x ((MulEquiv.toAdditive e).apply_symm_apply a)
  right_inv x := by ext a; exact congrArg x ((MulEquiv.toAdditive e).symm_apply_apply a)

lemma loops_connected (x : X) [SimplyConnectedSpace X] : PathConnectedSpace (Path x x) where
  nonempty := ⟨Path.refl x⟩
  joined p q := by
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p q
    exact ⟨⟨⟨F.eval,Path.continuous_uncurry_iff.mp F.continuous⟩,F.eval_zero,F.eval_one⟩⟩

lemma simple_of_pi1 [PathConnectedSpace X] (x : X)
    (h : Subsingleton (FundamentalGroup X x)) : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun y p => ?_⟩
  have hh : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).injective.subsingleton
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath
    (hh.elim (FundamentalGroup.fromPath (.mk p)) (FundamentalGroup.fromPath (.mk (.refl y)))))

variable (x : X) (n : ℕ)

abbrev indices (n : ℕ) := {i : Fin (n+1) // i ≠ 0}

abbrev Stage (x : X) (n : ℕ) := ↥(GenLoop (indices n) X x)

abbrev basepoint (x : X) (n : ℕ) : Stage x n := GenLoop.const

def initial : Stage x 0 ≃ₜ X := by
  have : IsEmpty (indices 0) := ⟨fun i => i.property (Fin.ext (by omega))⟩
  exact genLoopHomeoOfIsEmpty (indices 0) x

def loopIndex (n : ℕ) : indices n ≃ Fin n where
  toFun i := i.val.pred i.property
  invFun i := ⟨i.succ,Fin.succ_ne_zero i⟩
  left_inv i := Subtype.ext (Fin.succ_pred i.val i.property)
  right_inv i := Fin.pred_succ i

def successor : Stage x (n+1) ≃ₜ Path (basepoint x n) (basepoint x n) :=
  (GenLoop.congr x (loopIndex (n+1))).trans (GenLoop.loopHomeo 0)

def groupEquiv : π_ (n+1) X x ≃* FundamentalGroup (Stage x n) (basepoint x n) where
  toEquiv := homotopyGroupEquivFundamentalGroup 0
  map_mul' a b := by
    let m := fun (G) (_ : Group G) => ((· * ·) : G → G → G)
    have h := HomotopyGroup.auxGroup_indep (X := X) (x := x)
      (Classical.arbitrary (Fin (n+1))) 0
    have e := congr_fun₂ (congrArg (m (π_ (n+1) X x)) h) a b
    let t := homotopyGroupEquivFundamentalGroup (x := x) (0 : Fin (n+1))
    exact (congrArg t e).trans (t.apply_symm_apply (t a * t b))

def degreeOne (k : Type u) [Field k] [PathConnectedSpace (Stage x n)] :
    H k (Stage x n) 1 ≃ₗ[k] (Additive (π_ (n+1) X x) →+ k) :=
  (Scalar.degree_one k (basepoint x n)).trans (functionalCongr k (groupEquiv x n))

def Connected (x : X) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → Subsingleton (π_ (i+1) X x)

lemma stages [PathConnectedSpace X] (h : Connected x n) : PathConnectedSpace (Stage x n) := by
  induction n with
  | zero => exact (initial x).symm.pathConnectedSpace
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (Nat.lt_succ_self n)
    have := simple_of_pi1 (basepoint x n) (groupEquiv x n).symm.injective.subsingleton
    have := loops_connected (basepoint x n)
    exact (successor x n).symm.pathConnectedSpace

lemma stages_simple [PathConnectedSpace X] (h : Connected x (n+1)) :
    SimplyConnectedSpace (Stage x n) := by
  have := stages x n (fun i hi => h i (by omega))
  have := h n (Nat.lt_succ_self n)
  exact simple_of_pi1 (basepoint x n) (groupEquiv x n).symm.injective.subsingleton

end Monodromy.Singular.Hurewicz
