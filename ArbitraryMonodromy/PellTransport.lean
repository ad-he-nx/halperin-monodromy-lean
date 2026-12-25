module

public import ArbitraryMonodromy.HomotopyModel
public import ArbitraryMonodromy.CupAction

@[expose] public section

/-! An infinite image on actual degree-two cohomology from the Pell action. -/

noncomputable section
namespace Monodromy.Singular
open Fib CategoryTheory
universe v w
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    {Z : Type w} [TopologicalSpace Z]

namespace Fib.Condition
variable {k : Type*} [Field k] (h : Condition k π) (b : X) (n : ℕ)

def InfiniteImage : Prop :=
  (Set.range (fun g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b =>
    h.move g n)).Infinite

theorem infinite_of_powers (g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b)
    (ht : ∀ m : ℕ, 0 < m → (h.move g n)^m ≠ 1) : h.InfiniteImage b n := by
  let T := h.move g n
  have inj : Function.Injective (fun m : ℕ => T^m) := by
    have le (i j : ℕ) (e : T^i = T^j) : j ≤ i := by
      by_contra! hji
      apply ht (j-i) (by omega)
      apply mul_left_cancel (a := T^i)
      rw [mul_one,← pow_add,Nat.add_sub_of_le hji.le]
      exact e.symm
    exact fun {i j} e => le_antisymm (le j i e.symm) (le i j e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨m,rfl⟩
  induction m with
  | zero =>
    exact ⟨𝟙 _,LinearEquiv.ext fun x => h.move_id x⟩
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p ≫ g,LinearEquiv.ext fun x => ?_⟩
    change h.move p n = T^m at hp
    rw [move_comp,hp]
    change T ((T^m) x) = (T^(m+1)) x
    rw [pow_succ']
    rfl
end Fib.Condition

namespace PellExample
open Pell

/-- A topological realization of the data on degree two. -/
structure Realization (f : C(Z,Z)) where
  model : Model ℚ Z Cup
  grades : model.grade = Cup.monodromy.grade
  action : ∀ x : H ℚ Z 2, model.embed 2 (mapH ℚ f 2 x) =
    Cup.monodromy.rep gen (model.embed 2 x)

variable {f : C(Z,Z)} (R : Realization f)

lemma realizes_middle (v : V) : ∃ x : H ℚ Z 2, R.model.embed 2 x = Cup.middle v := by
  change Cup.middle v ∈ R.model.grade 2
  rw [R.grades]
  exact Cup.mem_grade.mpr ⟨_,Cup.form_weight v,Cup.form_eval v⟩

include R in
theorem infinite {B : Type*} [TopologicalSpace B] (e : ContinuousMap.HomotopyEquiv B Z)
    (T : H ℚ B 2 ≃ₗ[ℚ] H ℚ B 2)
    (inter : ∀ x, T (mapH ℚ e.toFun 2 x) = mapH ℚ e.toFun 2 (mapH ℚ f 2 x))
    (m : ℕ) (hm : 0 < m) : T^m ≠ 1 := by
  intro hi
  apply infinite_order m hm
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,hx⟩ := realizes_middle R v
  have aux (j : ℕ) :
      ∃ y, (T^j) (mapH ℚ e.toFun 2 x) = mapH ℚ e.toFun 2 y ∧
        R.model.embed 2 y = Cup.middle ((M^j) v) := by
    induction j with
    | zero => exact ⟨x,rfl,hx⟩
    | succ j ih =>
      obtain ⟨y,h1,h2⟩ := ih
      refine ⟨mapH ℚ f 2 y,?_,?_⟩
      · rw [pow_succ',mul_apply_eq_comp,h1,inter]
      · rw [R.action,h2,Cup.on_middle,gen_apply,pow_succ',mul_apply_eq_comp]
  obtain ⟨y,h1,h2⟩ := aux m
  rw [hi] at h1
  have hh : x = y := (homotopyEquiv (ModuleCat.of ℚ ℚ) e 2).injective h1
  rw [← hh,hx] at h2
  exact congrArg Cup.mid h2.symm

end PellExample

end Monodromy.Singular
