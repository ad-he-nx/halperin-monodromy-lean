module

public import ArbitraryMonodromy.DescendOrbitAverage
public import ArbitraryMonodromy.DescendLoops

@[expose] public section

/-! Descending cochains on small simplices. Positive degrees use a relative
representative. In degree zero the path condition descends constancy on
components of the exceptional neighbourhood. -/

noncomputable section
namespace Monodromy.Singular.Orbit.Cover
open Scalar Convexity
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

variable (h : Cover k G π A B)
include h

lemma zero_descent {x : co k X 0} (fixed : Invariant G x)
    (dx : Vanish (π ⁻¹' B) (d x)) :
    ∃ y : co k Y 0, Vanish B (d y) ∧ res π y = x := by
  choose f hf using h.onto
  let a := fun t => x (ContinuousMap.const _ (f t))
  let y : co k Y 0 := fun σ => a (σ (first 0))
  have hy : res π y = x := by
    funext σ
    obtain ⟨g,hg⟩ := (h.fibres (σ (first 0)) _).mp (hf (π (σ (first 0)))).symm
    have e : (action g).comp σ = ContinuousMap.const _ (f (π (σ (first 0)))) := by
      apply ContinuousMap.ext
      intro p
      rw [show p = first 0 from (inferInstance : Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _]
      exact hg
    exact (congrArg x e.symm).trans (congrFun (fixed g) σ)
  refine ⟨y,?_,hy⟩
  intro σ hs
  let b := narrow σ hs
  let l : B → π ⁻¹' B := fun t => ⟨f t.val,show π (f t.val) ∈ B by rw [hf];exact t.property⟩
  have hl (t) : B.restrictPreimage π (l t) = t := Subtype.ext (hf _)
  let u := l (b (StdSimplex.single 0))
  let v := l (b (StdSimplex.single 1))
  have j : Joined (B.restrictPreimage π u) (B.restrictPreimage π v) := by
    dsimp only [u,v]
    rw [hl,hl]
    exact ⟨toPath b⟩
  obtain ⟨g,hg,⟨p⟩⟩ := h.path u v j
  have e := dx ((inc _).comp (asSimplex p)) (by
    rintro _ ⟨t,rfl⟩
    exact (asSimplex p t).property)
  rw [←hy,d_res,res_apply] at e
  unfold y at e ⊢
  rw [differential_zero] at e ⊢
  simp only [ContinuousMap.comp_apply,asSimplex_target,asSimplex_source] at e
  change a (π (g • f (σ (StdSimplex.single 1)))) - a (π (f (σ (StdSimplex.single 0)))) = 0 at e
  rwa [h.translate,hf,hf] at e

lemma descent {x : co k X n} (fixed : Invariant G x) (dx : Vanish (π ⁻¹' B) (d x))
    (rel : n ≠ 0 → Vanish (π ⁻¹' B) x) :
    ∃ y : co k Y n, Vanish B (d y) ∧
      ∀ σ : Simplex X n, Set.range σ ⊆ π ⁻¹' A ∨ Set.range σ ⊆ π ⁻¹' B → res π y σ = x σ := by
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨y,dy,e⟩ := h.zero_descent fixed dx
    exact ⟨y,dy,fun σ _ => congrFun e σ⟩
  let P := fun σ : Simplex Y n => ∃ τ : Simplex X n, π.comp τ = σ
  let y : co k Y n := fun σ => if e : P σ then x e.choose else 0
  have hy : Vanish B y := by
    intro σ hs
    unfold y
    split
    · next e => exact rel hn _ ((inside _ π B).mp (by rwa [e.choose_spec]))
    · rfl
  refine ⟨y,hy.diff,?_⟩
  intro σ hs
  rcases hs with ha|hb
  · have e : P (π.comp σ) := ⟨σ,rfl⟩
    obtain ⟨g,hg⟩ := h.orbit σ e.choose ((inside _ π A).mpr ha) e.choose_spec.symm
    rw [res_apply,show y (π.comp σ) = x e.choose from dite_eq_left e,← hg]
    exact congrFun (fixed g) σ
  · exact (hy _ ((inside _ π B).mpr hb)).trans (rel hn σ hb).symm

omit [ContinuousConstSMul G X] in
lemma descend_diff {x : co k X n} {y : co k Y n}
    (hy : ∀ σ : Simplex X n, Set.range σ ⊆ π ⁻¹' A ∨ Set.range σ ⊆ π ⁻¹' B → res π y σ = x σ)
    (z : co k Y (n+1)) (hz : d x = res π z) : Vanish A (z - d y) := by
  intro σ hs
  obtain ⟨τ,rfl⟩ := h.simplex σ hs
  have e := equal_diff (fun s t => hy s (.inl t)) τ ((inside _ π A).mp hs)
  rw [d_res,hz] at e
  exact sub_eq_zero.mpr e.symm

end Monodromy.Singular.Orbit.Cover
