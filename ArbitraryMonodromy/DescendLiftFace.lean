module

public import ArbitraryMonodromy.DescendLiftMap
public import ArbitraryMonodromy.FilteredFaceCup
public import ArbitraryMonodromy.FilteredSelector

@[expose] public section

/-! A cochain built from the indicator of one face restricts to the
fundamental cochain on that face and vanishes on the other faces. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : C(Y,X)}
    {p n m q i j : ℕ} {s : Simplex X (p+1)} {V : ModuleCat.{u} k}


lemma omit_avoids (i : ℕ) (t : Fin (p+1)) : (omitAt p i t).val ≠ i := by
  rw [omit_val]
  split <;> omega

lemma omit_hits (i : ℕ) (hi : i ≤ p+1) (t : Fin (p+2)) (h : t.val ≠ i) :
    ∃ r, omitAt p i r = t := by
  by_cases lt : t.val < i
  · exact ⟨⟨t.val,by omega⟩,Fin.ext (ite_eq_left lt)⟩
  · refine ⟨⟨t.val-1,by omega⟩,Fin.ext ?_⟩
    rw [omit_val]
    simp only
    split <;> omega

lemma omit_only (hi : i ≤ p+1) (hj : j ≤ p+1)
    {f g : Fin (n+1) →o Fin (p+1)} (hf : Function.Surjective f)
    (e : (omitAt p i).comp f = (omitAt p j).comp g) : i = j := by
  by_contra h
  obtain ⟨r,hr⟩ := omit_hits (p := p) i hi ⟨j,by omega⟩ (Ne.symm h)
  obtain ⟨a,rfl⟩ := hf r
  exact omit_avoids j (g a)
    (congrArg Fin.val ((DFunLike.congr_fun e a).symm.trans hr))

lemma subC_faceCup (e : p + q = n) (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1)
    (x : Lift π s q → V) :
    subC π s (omitAt p i) V n (faceCup π s V (omitAt p j) e x) =
      if i = j then baseCup π (s.comp (onDelta (omitAt p i))) V e
        (subC π s (omitAt p i) V q x) else 0 := by
  classical
  funext a
  change faceCup π s V (omitAt p j) e x (sub (omitAt p i) a) = _
  rw [faceCup_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,baseCup_apply]
    have eq : (sub (omitAt p i) a).θ.comp (front e) = omitAt p i ↔
        a.θ.comp (front e) = OrderHom.id := by
      constructor
      · intro h
        exact OrderHom.ext _ _ (funext fun t => omit_inj p i (DFunLike.congr_fun h t))
      · intro h
        exact OrderHom.ext _ _ (funext fun t => congrArg (omitAt p i) (DFunLike.congr_fun h t))
    rw [if_congr eq rfl rfl]
    rfl
  · rw [ite_eq_right he,ite_eq_right]
    · rfl
    · intro h
      exact he (omit_only hj hi (f := OrderHom.id) (g := a.θ.comp (front e))
        Function.surjective_id h.symm).symm

end Monodromy.Singular.Lift
