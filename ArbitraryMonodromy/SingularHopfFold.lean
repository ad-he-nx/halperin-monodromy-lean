module

public import ArbitraryMonodromy.FilteredWedge
public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! Gluing two based maps on a wedge of spheres. -/

noncomputable section
namespace Monodromy.Singular.Sphere
variable {E : Type} [NormedAddCommGroup E] {X : Type} [TopologicalSpace X]

lemma glue_wedge (b : Shell E) (p q : C(Shell E,X)) (h : p b = q b) :
    ∃ f : C(W b,X), f.comp (in₀ b) = p ∧ f.comp (in₁ b) = q := by
  classical
  let f (z : W b) := if z.val.2 = b then p z.val.1 else q z.val.2
  have h₀ (z : W b) (hz : z.val.2 = b) : f z = p z.val.1 := ite_eq_left hz
  have h₁ (z : W b) (hz : z.val.1 = b) : f z = q z.val.2 := by
    by_cases he : z.val.2 = b
    · rw [h₀ z he,hz,he,h]
    · exact ite_eq_right he
  have hc : Continuous f := by
    let A := {z : W b | z.val.2 = b}
    let B := {z : W b | z.val.1 = b}
    have ha : IsClosed A :=
      isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
    have hb : IsClosed B :=
      isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const
    have hs : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun z => z.property.symm)
    have hfa : ContinuousOn f A :=
      (p.continuous.comp (continuous_fst.comp continuous_subtypeVal)).continuousOn.congr h₀
    have hfb : ContinuousOn f B :=
      (q.continuous.comp (continuous_snd.comp continuous_subtypeVal)).continuousOn.congr h₁
    rw [← continuousOn_univ,← hs]
    exact hfa.union_of_isClosed hfb ha hb
  exact ⟨⟨f,hc⟩,ContinuousMap.ext (fun y => h₀ (in₀ b y) rfl),
    ContinuousMap.ext (fun y => h₁ (in₁ b y) rfl)⟩

lemma constant_positive (b : X) (n : ℕ) (u : H ℚ X (n+1)) :
    mapH ℚ (ContinuousMap.const X b) (n+1) u = 0 := by
  let p := ContinuousMap.const Unit b
  let q := ContinuousMap.const X ()
  change induce (ModuleCat.of ℚ ℚ) (p.comp q) _ _ = 0
  rw [induce_comp,LinearMap.comp_apply,Fib.Contractible.positive (mapH ℚ p (n+1) u),map_zero]

end Monodromy.Singular.Sphere
