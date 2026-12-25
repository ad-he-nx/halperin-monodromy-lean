module

public import ArbitraryMonodromy.AssociatedLayer

@[expose] public section

/-! Uniqueness of the nondegenerate base simplex and the surjective
ordinal through which a simplex of exact projected dimension factors. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

open SimplexData
variable {p : ℕ} {σ : Simplex X n} {τ υ : Simplex X p}
    {f g : Fin (n+1) →o Fin (p+1)}

lemma missVertex (f : Fin (n+1) →o Fin (p+2)) (i : Fin (p+2))
    (h : ∀ x, f x ≠ i) : ∃ g, (omitAt p i.val).comp g = f := by
  let g : Fin (n+1) →o Fin (p+1) :=
    ⟨fun x => ⟨if (f x).val < i.val then (f x).val else (f x).val-1,
      by have := h x; split <;> omega⟩,by
        intro x y le
        have := f.monotone le
        simp only [Fin.le_def]
        split_ifs <;> omega⟩
  refine ⟨g,?_⟩
  ext x
  have := h x
  change (omitAt p i.val (g x)).val = _
  rw [omit_val]
  have gv : (g x).val = if (f x).val < i.val then (f x).val else (f x).val-1 := rfl
  rw [gv]
  split_ifs <;> omega

lemma ordinalSection (h : Function.Surjective f) (j : Fin (n+1)) :
    ∃ s : Fin (p+1) →o Fin (n+1), f.comp s = OrderHom.id ∧ s (f j) = j := by
  have aux (i : Fin (p+1)) : ∃ x, f x = i ∧ (i = f j → x = j) := by
    by_cases e : i = f j
    · exact ⟨j,e.symm,fun _ => rfl⟩
    obtain ⟨x,hx⟩ := h i
    exact ⟨x,hx,fun a => (e a).elim⟩
  choose s hs he using aux
  have sm : Monotone s := by
    intro x y le
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    by_contra! h
    have := f.monotone h.le
    rw [hs,hs] at this
    exact lt.not_ge this
  exact ⟨⟨s,sm⟩,OrderHom.ext _ _ (funext hs),he _ rfl⟩

lemma ordinalRigid (g : Fin (p+1) →o Fin (p+1)) (h : Function.Surjective g) :
    g = OrderHom.id :=
  OrderHom.ext _ _ (g.monotone.strictMono_of_injective
    (Finite.injective_iff_surjective.mpr h)).eq_id

lemma ExactDim.surjective (h : ExactDim σ p) (e : σ = τ.comp (onDelta f)) :
    Function.Surjective f := by
  intro i
  cases p with
  | zero => exact ⟨0,by omega⟩
  | succ p =>
    by_contra! hn
    obtain ⟨u,hu⟩ := missVertex f i hn
    apply h.2 p (Nat.lt_succ_self _)
    refine ⟨τ.comp (onDelta (omitAt p i.val)),u,?_⟩
    rw [e,← hu,onDelta_comp]
    rfl

lemma ExactDim.target (h : ExactDim σ p) (e : σ = τ.comp (onDelta f)) :
    ExactDim τ p := by
  refine ⟨Factors.self _,fun m lt hm => h.2 m lt ?_⟩
  rw [e]
  exact hm.face _

lemma ExactDim.unique (h : ExactDim σ p) (e : σ = τ.comp (onDelta f))
    (e' : σ = υ.comp (onDelta g)) : τ = υ ∧ f = g := by
  have each (i : Fin (n+1)) : τ = υ ∧ f i = g i := by
    obtain ⟨s,hs,hi⟩ := ordinalSection (h.surjective e) i
    have a : τ = υ.comp (onDelta (g.comp s)) := by
      rw [onDelta_comp,← ContinuousMap.comp_assoc,← e',e,ContinuousMap.comp_assoc,
        ← onDelta_comp,hs,onDelta_id]
      rfl
    have b := ordinalRigid _ ((h.target e).surjective a)
    rw [b,onDelta_id] at a
    refine ⟨a,?_⟩
    have eq : g (s (f i)) = f i := DFunLike.congr_fun b (f i)
    rw [hi] at eq
    exact eq.symm
  exact ⟨(each 0).1,OrderHom.ext _ _ (funext fun i => (each i).2)⟩

end Monodromy.Singular
