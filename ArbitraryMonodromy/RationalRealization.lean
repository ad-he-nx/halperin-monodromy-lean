module

public import ArbitraryMonodromy.RationalFunctional
public import ArbitraryMonodromy.SingularHopfFunctional
public import ArbitraryMonodromy.DescendRationalFirst

@[expose] public section

/-! Identifying the image of rational homotopy by integral realization up to a multiple. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Sphere Singular.Hurewicz Module
open scoped Topology TensorProduct nonZeroDivisors
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)

def evaluate : rationalGroup x n →ₗ[ℚ] Dual ℚ ((minimalForms X).Q (n+2)) :=
  (pairing x n).flip

theorem evaluate_sphere (p : ↥(GenLoop (Fin (n+2)) X x)) :
    evaluate x n (1 ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : π_ (n+2) X x)) =
      functional (pull (sphereMap p)) :=
  LinearMap.ext fun v => pairing_apply x n v p

omit [SimplyConnectedSpace X] in
/-- A rational homotopy class is one integral class divided by a
nonzero integer. This holds without a finite-generation assumption. -/
theorem clear_denominator (v : rationalGroup x n) :
    ∃ (d : ℤ) (_ : d ≠ 0) (p : ↥(GenLoop (Fin (n+2)) X x)),
      d • v = (1:ℚ) ⊗ₜ[ℤ] (Additive.ofMul ⟦p⟧ : Additive (π_ (n+2) X x)) := by
  let t := TensorProduct.mk ℤ ℚ (Additive (π_ (n+2) X x)) 1
  obtain ⟨⟨a,d⟩,he⟩ := IsLocalizedModule.surj ℤ⁰ t v
  obtain ⟨p,hp⟩ := Quotient.exists_rep a.toMul
  refine ⟨d.val,mem_nonZeroDivisors_iff_ne_zero.mp d.property,p,?_⟩
  rw [hp]
  exact he

theorem evaluate_range : LinearMap.range (evaluate x n) = geometric x n := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨d,hd,p,hp⟩ := clear_denominator x n v
    have hm := mem_geometric x (sphereMap p) (sphereMap_pt p)
    rw [←evaluate_sphere x n p,←hp,map_zsmul,←Int.cast_smul_eq_zsmul ℚ] at hm
    have hn : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    exact (geometric x n).smul_mem_iff hn |>.mp hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨p,hp⟩ := (basedEquiv x n).surjective ⟨f,hf⟩
    have e : sphereMap p = f := congrArg Subtype.val hp
    exact ⟨_,(evaluate_sphere x n p).trans (congrArg (fun u : C(S n,X) => functional (pull u)) e)⟩

theorem pairing_ker :
    LinearMap.ker (pairing x n) = (geometric x n).dualCoannihilator := by
  rw [←evaluate_range]
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_dualCoannihilator]
  constructor
  · rintro h _ ⟨u,rfl⟩
    change pairing x n v u = 0
    rw [h]
    rfl
  · intro h
    exact LinearMap.ext fun u => h _ ⟨u,rfl⟩

/-- Realizability up to a nonzero integral multiple, as measured on
all degree-(n+2) indecomposables at once. -/
def Realizable (x : X) (n : ℕ) : Prop :=
  ∀ a : AlgebraMap X n, ∃ d : ℤ, d ≠ 0 ∧
    ∃ f : C(S n,X), f (pt n) = x ∧ d • functional a = functional (pull f)

theorem realizable_iff : Realizable x n ↔ geometric x n = ⊤ := by
  constructor
  · intro h
    apply (geometric_top x n).mpr
    intro a
    obtain ⟨d,hd,f,hf,he⟩ := h a
    have hm := mem_geometric x f hf
    rw [←he,←Int.cast_smul_eq_zsmul ℚ] at hm
    exact ((geometric x n).smul_mem_iff (by exact_mod_cast hd : (d:ℚ) ≠ 0)).mp hm
  · intro h a
    have hs := LinearMap.range_eq_top.mp ((evaluate_range x n).trans h)
    obtain ⟨v,hv⟩ := hs (functional a)
    obtain ⟨d,hd,p,hp⟩ := clear_denominator x n v
    refine ⟨d,hd,sphereMap p,sphereMap_pt p,?_⟩
    rw [←hv,←map_zsmul,hp,evaluate_sphere x n p]

theorem realizable_injective (h : Realizable x n) : Function.Injective (pairing x n) := by
  rw [←LinearMap.ker_eq_bot,pairing_ker,(realizable_iff x n).mp h,Submodule.dualCoannihilator_top]

theorem realizable_iff_injective [FiniteDimensional ℚ ((minimalForms X).Q (n+2))] :
    Realizable x n ↔ Function.Injective (pairing x n) := by
  refine ⟨realizable_injective x n,fun h => ?_⟩
  rw [realizable_iff,←Subspace.dualCoannihilator_dualAnnihilator_eq (W := geometric x n),
    ←pairing_ker,LinearMap.ker_eq_bot.mpr h,Submodule.dualAnnihilator_bot]

end Monodromy.PL.Hopf

