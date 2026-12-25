module

public import ArbitraryMonodromy.Characters

@[expose] public section

/-! A character of finite order on a connected group is constant.
Consequently the finite module of characters is free over the integers. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {ι : Type b} [Fintype ι]
    (P : GradedAction k G A) (B : Basis ι k A)

variable {P B} (h : Diagonal P B)

open Polynomial
namespace Diagonal

omit [Fintype ι] in
lemma finite_order {a : h.lattice} {n : ℕ} (hn : 0 < n) (ha : n • a = 0) : a = 0 := by
  obtain ⟨⟨f,hf,ev⟩,_,one⟩ := h.regular a
  have fin : (f '' origin P).Finite := by
    refine (finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hn (1 : k))).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    have e : a.val.toMul ^ n = 1 := congrArg (fun x : h.lattice => x.val.toMul) ha
    have h₁ : a.val.toMul ⟨g,hg⟩ ^ n = 1 := congrFun e ⟨g,hg⟩
    change IsRoot _ _
    simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    rw [ev ⟨g,hg⟩, ← Units.val_pow_eq_pow_val, h₁,Units.val_one]
  apply Subtype.ext
  apply Additive.ext
  funext g
  apply Units.ext
  change (a.val.toMul g : k) = 1
  rw [← ev g,Zariski.finite_on_component P.functions hf fin g.property,
    ev ⟨1,Zariski.self _ _⟩,one,Units.val_one]

omit [Fintype ι] in
instance torsion_free : Module.IsTorsionFree ℤ h.lattice := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro r a ha
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  apply h.finite_order (Int.natAbs_pos.mpr hr)
  rw [← natCast_zsmul a r.natAbs,Int.natCast_natAbs]
  rcases le_total 0 r with pos | neg
  · rwa [abs_of_nonneg pos]
  · rw [abs_of_nonpos neg,neg_smul,ha,neg_zero]

theorem free : Module.Free ℤ h.lattice := inferInstance

omit [Fintype ι] in
def evaluation (g : origin P) : h.lattice →ₗ[ℤ] Additive kˣ :=
  AddMonoidHom.toIntLinearMap {
    toFun a := Additive.ofMul (a.val.toMul g)
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }

end Diagonal
end Monodromy.Torus
