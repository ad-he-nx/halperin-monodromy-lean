module

public import ArbitraryMonodromy.PureStructure

@[expose] public section

/-! Variable nilpotence implies finiteness of the homogeneous quotient. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

variable [Fintype ι]

theorem finite_of_full (full : Full F) : FiniteDimensional k (S ⧸ relations F) := by
  obtain ⟨e,he⟩ := full
  have H : Powers.ideal k e ≤ relations F := Ideal.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact he j)
  let f := (Ideal.Quotient.factorₐ k H).toLinearMap
  have := Powers.finite_dimensional k e
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ x,rfl⟩

omit [Fintype ι] in
lemma Weights.graded (H : Weights w F) : GradedIdeal w (relations F) := by
  have h := (graded_bot (k := k) w).join (l := F.map Prod.fst) (by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,H.homogeneous g hg⟩)
  simpa only [joinList,sup_bot_eq] using h



end Monodromy.Pure
