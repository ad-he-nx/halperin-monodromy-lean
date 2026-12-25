module

public import ArbitraryMonodromy.SingularHopfCover
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! The complex Hopf map sends a unit vector to the line it spans.
Scalar multiplication is free and transitive on each fibre. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf

abbrev S (ι : Type) [Fintype ι] := Metric.sphere (0 : EuclideanSpace ℂ ι) 1
abbrev T := Metric.sphere (0 : ℂ) 1

lemma dim_S (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Unit ⊕ Fin n)) = 2*n+2 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace]
  simp
  ring

lemma dim_T : Module.finrank ℝ ℂ = 0+2 := Complex.finrank_real_complex

theorem connected_T : PathConnectedSpace T := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  exact isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ zero_le_one

lemma norm_T (c : T) : ‖c.val‖ = 1 := by
  simp

def identity : T := ⟨1,by simp⟩

variable {ι : Type} [Fintype ι]

lemma norm_S (v : S ι) : ‖v.val‖ = 1 := by
  simp

lemma nonzero (v : S ι) : v.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_S v).symm ▸ one_ne_zero)

lemma nz (v : S ι) : v.val.ofLp ≠ 0 :=
  fun h => nonzero v ((WithLp.ofLp_injective 2) h)

def proj (ι : Type) [Fintype ι] : C(S ι,Lines ι) where
  toFun v := Projectivization.mk ℂ v.val.ofLp (nz v)
  continuous_toFun := Projectivization.continuous_mk
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal) nz

def act (c : T) (v : S ι) : S ι :=
  ⟨c.val • v.val,by simp [norm_smul]⟩

@[fun_prop]
lemma continuous_act : Continuous fun y : T × S ι => act y.1 y.2 :=
  ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

lemma act_proj (c : T) (v : S ι) : proj ι (act c v) = proj ι v :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c.val,rfl⟩

lemma act_identity (v : S ι) : act identity v = v :=
  Subtype.ext (one_smul ℂ _)

lemma inner_act (c : T) (v : S ι) : inner ℂ v.val (act c v).val = c.val := by
  change inner ℂ v.val (c.val • v.val) = c.val
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,norm_S]
  simp

lemma act_free (v : S ι) : Function.Injective fun c => act c v := by
  intro c d h
  exact Subtype.ext ((inner_act c v).symm.trans
    ((congrArg (fun w : S ι => inner ℂ v.val w.val) h).trans (inner_act d v)))

lemma act_transitive {v w : S ι} (h : proj ι w = proj ι v) : ∃ c : T, act c v = w := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have he : a • v.val = w.val := WithLp.ofLp_injective 2 ha
  have hnorm := congrArg (fun x => ‖x‖) he
  rw [norm_smul,norm_S,norm_S,mul_one] at hnorm
  exact ⟨⟨a,by simpa [Metric.mem_sphere] using hnorm⟩,Subtype.ext he⟩

end Monodromy.Projective.PU.Hopf
