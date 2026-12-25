module

public import ArbitraryMonodromy.SingularGeneratorQ

@[expose] public section

/-! A bound on the degrees of the indecomposables makes the
corresponding finite stage a full model. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (B : DGA k) {n : ℕ}

namespace Minimal

def Stops (n : ℕ) : Prop := ∀ i, n+1 < i → Subsingleton ((limit B).Q i)

theorem stops_iff : Stops B n ↔ ∀ m ≥ n, Subsingleton (generators B m).V := by
  constructor
  · intro h m hm
    have := h (m+2) (by omega)
    exact (indecomposables B m).injective.subsingleton
  intro h i hi
  obtain ⟨m,rfl⟩ : ∃ m, i = m+2 := ⟨i-2,by omega⟩
  have := h m (by omega)
  exact (indecomposables B m).surjective.subsingleton

theorem finite_stage (h : Stops B n) (i : ℕ) : Function.Bijective ((inclusion B n).map i) := by
  refine ⟨inclusion_inj B n i,?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i ≤ n+1
    · exact (inclusion_bij B hi).2
    intro x
    have hz : ((limit B).decomposable i).mkQ x = 0 := (h i (by omega)).allEq _ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hz
    exact (inclusion B n).contains_products i ih hz

theorem finite_quasiIso (hc : B.SimplyConnected) (h : Stops B n) :
    (compare B n).QuasiIso := by
  intro i
  have b := finite_stage B h
  have s := (inclusion B n).mapH_surj (b i).2 (b (i+1)).1
  have t := (inclusion B n).mapH_inj (b i).1 (fun j _ => (b j).2)
  have he : (compare B n).mapH i = ((projection B).mapH i).comp ((inclusion B n).mapH i) :=
    LinearMap.ext fun x => (projection_inclusion_H B n i x).symm
  rw [he]
  exact (quasiIso B hc i).comp ⟨t,s⟩

end Minimal
end Monodromy.PL.DGA
