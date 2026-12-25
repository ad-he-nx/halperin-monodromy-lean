module

public import ArbitraryMonodromy.OcticAction

@[expose] public section

/-! The trace of each coordinate pair is one of the two axes of the Pell form. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

def axis : Pell.V →ₗ[ℚ] H ℚ T 2 where
  toFun v := v.1 • A + v.2 • B
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' r v := by simp [smul_add,mul_smul]

def trace : H ℚ T 2 →ₗ[ℚ] H ℚ T 2 :=
  LinearMap.id + R 2 + (R 2).comp (R 2) + (R 2).comp ((R 2).comp (R 2))

lemma trace_apply (z : H ℚ T 2) :
    trace z = z + R 2 z + R 2 (R 2 z) + R 2 (R 2 (R 2 z)) := rfl

lemma rot_pair (i j : Fin 4) : R 2 (pair i j) = cupH (R 1 (x i)) (R 1 (x j)) :=
  mapH_cup _ _ _

lemma p01 : R 2 (pair 0 1) = pair 1 2 := by rw [rot_pair,rot0,rot1]; rfl
lemma p12 : R 2 (pair 1 2) = pair 2 3 := by rw [rot_pair,rot1,rot2]; rfl
lemma p23 : R 2 (pair 2 3) = pair 0 3 := by
  rw [rot_pair,rot2,rot3,map_neg,Torus.anti ℚ 3 0,neg_neg]; rfl
lemma p03 : R 2 (pair 0 3) = pair 0 1 := by
  rw [rot_pair,rot0,rot3,map_neg,Torus.anti ℚ 1 0,neg_neg]; rfl
lemma p02 : R 2 (pair 0 2) = pair 1 3 := by rw [rot_pair,rot0,rot2]; rfl
lemma p13 : R 2 (pair 1 3) = pair 0 2 := by
  rw [rot_pair,rot1,rot3,map_neg,Torus.anti ℚ 2 0,neg_neg]; rfl

lemma trace_pair (i j : Fin 4) (h : i < j) : trace (pair i j) ∈ axis.range := by
  have ha : A ∈ axis.range := ⟨(1,0),by simp [axis]⟩
  have hb : B ∈ axis.range := ⟨(0,1),by simp [axis]⟩
  have hu (z) (e : z = A) : z ∈ axis.range := e.symm ▸ ha
  have hv (z) (e : z = B) : z ∈ axis.range := e.symm ▸ hb
  have cases : (i = 0 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 3) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply hu; rw [trace_apply,p01,p12,p23,A]; abel
  · apply hv; rw [trace_apply,p02,p13,p02,B]; module
  · apply hu; rw [trace_apply,p03,p01,p12,A]; abel
  · apply hu; rw [trace_apply,p12,p23,p03,A]; abel
  · apply hv; rw [trace_apply,p13,p02,p13,B]; module
  · apply hu; rw [trace_apply,p23,p03,p01,A]; abel

lemma fixed_span
    (hs : ∀ z : H ℚ T 2, z ∈ Submodule.span ℚ {v | ∃ i j : Fin 4, i < j ∧ pair i j = v})
    {z : H ℚ T 2} (hz : R 2 z = z) : ∃ v : Pell.V, z = v.1 • A + v.2 • B := by
  have le : Submodule.span ℚ {v | ∃ i j : Fin 4, i < j ∧ pair i j = v} ≤
      axis.range.comap trace := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,h,rfl⟩
    exact trace_pair i j h
  have ht : trace z ∈ axis.range := le (hs z)
  have he : z = (1/4:ℚ) • trace z := by rw [trace_apply,hz,hz,hz]; module
  obtain ⟨v,hv⟩ := axis.range.smul_mem (1/4:ℚ) ht
  exact ⟨v,he.trans hv.symm⟩

end Monodromy.Singular.Octic.Forms

