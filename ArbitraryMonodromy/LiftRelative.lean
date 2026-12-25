module

public import ArbitraryMonodromy.LiftView
public import ArbitraryMonodromy.RelativeFirst
public import ArbitraryMonodromy.FilteredRelative

@[expose] public section

/-! Lifted cochains relative to the boundary are exactly restrictions from Fᵖ. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData

lemma exact_iff_surj (hs : ExactDim s p) (a : Lift π s n) :
    ExactDim (π.comp a.σ) p ↔ Function.Surjective a.θ := by
  refine ⟨fun h => h.surjective a.eqn,fun h => ⟨⟨s,a.θ,a.eqn⟩,?_⟩⟩
  intro m hm hf
  obtain ⟨g,hg,_⟩ := ordinalSection h 0
  have H := hf.face g
  rw [a.eqn,ContinuousMap.comp_assoc,← onDelta_comp,hg,onDelta_id] at H
  exact hs.2 m hm H

lemma view_relative (hs : ExactDim s p) {x : Cochains ((pullback π).obj L) n}
    (hx : x ∈ filtration π p n ((pullback π).obj L)) :
    Relative (view π s L n x) := by
  intro a ha
  have small : ∃ m < p, Factors (π.comp a.σ) m := by
    by_contra! h
    exact ha ((exact_iff_surj hs a).mp ⟨⟨s,a.θ,a.eqn⟩,h⟩)
  obtain ⟨m,hm,hf⟩ := small
  exact (congrArg (atLift L a) (hx a.σ m (by omega) hf)).trans (map_zero _)

lemma view_vanish {x : Cochains ((pullback π).obj L) n}
    (hx : x ∈ filtration π ((p : ℤ)+1) n ((pullback π).obj L)) :
    view π s L n x = 0 := by
  funext a
  exact (congrArg (atLift L a) (hx a.σ p (by omega) ⟨s,a.θ,a.eqn⟩)).trans (map_zero _)

lemma view_degenerate {x : Cochains ((pullback π).obj L) n}
    (hx : x ∈ filtration π p n ((pullback π).obj L)) (hs : ¬ExactDim s p) :
    view π s L n x = 0 := by
  have small : ∃ m < p, Factors s m := by
    by_contra! h
    exact hs ⟨Factors.self _,h⟩
  obtain ⟨m,hm,hf⟩ := small
  funext a
  have H : Factors (π.comp a.σ) m := by rw [a.eqn]; exact hf.face _
  exact (congrArg (atLift L a) (hx a.σ m (by omega) H)).trans (map_zero _)

lemma view_onto (hs : ExactDim s p) {y : Lift π s n → L.obj (stalk s)}
    (hy : Relative y) :
    ∃ x ∈ filtration π p n ((pullback π).obj L), view π s L n x = y := by
  classical
  let goes (σ : Simplex Y n) := ∃ θ : Fin (n+1) →o Fin (p+1), π.comp σ = s.comp (onDelta θ)
  let get (σ : Simplex Y n) (h : goes σ) : Lift π s n := ⟨h.choose,σ,h.choose_spec⟩
  let x : Cochains ((pullback π).obj L) n := fun σ =>
    if h : goes σ then (atLift L (get σ h)).symm (y (get σ h)) else 0
  refine ⟨x,?_,?_⟩
  · intro σ m lt hf
    dsimp only [x]
    by_cases h : goes σ
    · erw [dite_eq_left h]
      have hn : ¬Function.Surjective (get σ h).θ :=
        fun g => ((exact_iff_surj hs _).mpr g).2 m (by omega) hf
      erw [hy _ hn,map_zero]
      rfl
    · exact dite_eq_right h
  · funext a
    have hg : goes a.σ := ⟨a.θ,a.eqn⟩
    change atLift L a (x a.σ) = _
    dsimp only [x]
    erw [dite_eq_left hg]
    by_cases h : ExactDim (π.comp a.σ) p
    · have eq : get a.σ hg = a :=
        Lift.ext (h.unique (get a.σ hg).eqn a.eqn).2 rfl
      have ee : ∀ b : Lift π s n, ∀ e : b.σ = a.σ,
          b = a → atLift L a (e ▸ (atLift L b).symm (y b)) = y a := by
        intro b _ h
        subst b
        exact (atLift L a).apply_symm_apply _
      exact ee (get a.σ hg) rfl eq
    · have hz := hy a (mt (exact_iff_surj hs _).mpr h)
      have hw := hy (get a.σ hg) (mt (exact_iff_surj hs _).mpr h)
      rw [hw,map_zero,map_zero,hz]

end Lift

end Monodromy.Singular
