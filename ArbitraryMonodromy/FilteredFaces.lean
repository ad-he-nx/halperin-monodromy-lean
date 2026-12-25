module

public import ArbitraryMonodromy.FilteredFundamental

@[expose] public section

/-! Restriction to one base face is surjective on cochains. Extend
cochains by zero outside the face. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

def FaceIso (π : ContinuousMap Y X) (V : ModuleCat.{u} k) : Prop :=
  ∀ {p : ℕ} (s : Simplex X (p+1)) (i : ℕ), i ≤ p+1 →
    ∀ n : ℕ, Function.Bijective (subH π s (omitAt p i) V n)

abbrev side (t : Simplex X (p+1)) (i : ℕ) := t.comp (onDelta (omitAt p i))

lemma omit_miss (j : Fin (p+1)) : (omitAt p i j).val ≠ i := by
  rw [omit_val]
  split <;> omega

lemma lift_away (hi : i ≤ p+1) (a : Lift π t n) (ha : ∀ j, (a.θ j).val ≠ i) :
    ∃ b : Lift π (side t i) n, sub (omitAt p i) b = a := by
  let f : Fin (n+1) →o Fin (p+1) := {
    toFun j := ⟨if (a.θ j).val < i then (a.θ j).val else (a.θ j).val-1, by
      have := (a.θ j).isLt
      have := ha j
      split <;> omega⟩
    monotone' := by
      intro x y le
      have he : (a.θ x).val ≤ (a.θ y).val := a.θ.monotone le
      simp only [Fin.le_def]
      split_ifs <;> omega }
  have eq : (omitAt p i).comp f = a.θ := by
    ext j
    have := ha j
    have hf : (f j).val = if (a.θ j).val < i then (a.θ j).val else (a.θ j).val-1 := rfl
    simp only [OrderHom.comp_coe,Function.comp_apply,omit_val,hf]
    split_ifs <;> omega
  have he : π.comp a.σ = (side t i).comp (onDelta f) := by
    rw [a.eqn,← eq,onDelta_comp]
    rfl
  exact ⟨⟨f,a.σ,he⟩,Lift.ext eq rfl⟩

lemma sub_omit_inj (i : ℕ) :
    Function.Injective (sub (π := π) (s := t) (n := n) (omitAt p i)) := by
  intro a b he
  apply Lift.ext
  · apply OrderHom.ext
    funext j
    exact omit_inj p i (DFunLike.congr_fun (congrArg Lift.θ he) j)
  · exact congrArg (fun z : Lift π t n => z.σ) he

open Classical in
def extendSide (t : Simplex X (p+1)) (i : ℕ) (x : Lift π (side t i) n → V)
    (a : Lift π t n) : V :=
  if h : ∃ b, sub (s := t) (omitAt p i) b = a then x h.choose else 0

lemma sub_extend (t : Simplex X (p+1)) (i : ℕ) (x : Lift π (side t i) n → V) :
    subC π t (omitAt p i) V n (extendSide t i x) = x := by
  funext b
  change extendSide t i x (sub (omitAt p i) b) = x b
  unfold extendSide
  split
  · next h => exact congrArg x (sub_omit_inj _ h.choose_spec)
  · next h => exact (h ⟨b,rfl⟩).elim

lemma sub_closed {x : Lift π t n → V} (hx : d π t V n x = 0) (i : ℕ) :
    d π (side t i) V n (subC π t (omitAt p i) V n x) = 0 := by
  rw [← sub_d,hx,map_zero]

end Monodromy.Singular.Lift
