module

public import ArbitraryMonodromy.LiftCrossing

@[expose] public section

/-! The top relative product depends only on the two restrictions. -/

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
variable {r q j : ℕ} {V W U : ModuleCat.{u} k}
variable {S : Simplex X t} {e : p+r=t} {h : a+b=n}
    {x : Lift π S a → V} {y : Lift π S b → W}

lemma rel_zero (π : C(Y,X)) (S : Simplex X t) (V : ModuleCat.{u} k) (n : ℕ) :
    Relative (0 : Lift π S n → V) := fun _ _ => rfl

lemma aw_relative (e : p+r=t) (B : V →ₗ[k] W →ₗ[k] U) (h : a+b=n)
    (hx : Relative (subC π S (front e) V a x)) (hy : Relative (subC π S (back e) W b y)) :
    Relative (aw π S B h x y) := by
  intro z hn
  rw [aw_apply]
  by_cases nx : x (z.face (front h)) = 0
  · rw [nx,map_zero,LinearMap.zero_apply]
  by_cases ny : y (z.face (back h)) = 0
  · rw [ny,map_zero]
  have eq := crossing e h z hx hy nx ny
  exfalso
  apply hn
  intro i
  by_cases le : i.val ≤ p
  · obtain ⟨u,hu⟩ := front_factor e h z eq.le
    have sur : Function.Surjective u.θ := by
      by_contra hn
      apply nx
      rw [← hu]
      exact hx u hn
    obtain ⟨j,hj⟩ := sur ⟨i.val,by omega⟩
    refine ⟨front h j,?_⟩
    change (z.face (front h)).θ j = _
    rw [← hu]
    have hval := congrArg Fin.val hj
    exact Fin.ext hval
  · obtain ⟨u,hu⟩ := back_factor e h z eq.ge
    have sur : Function.Surjective u.θ := by
      by_contra hn
      apply ny
      rw [← hu]
      exact hy u hn
    obtain ⟨j,hj⟩ := sur ⟨i.val-p,by omega⟩
    refine ⟨back h j,?_⟩
    change (z.face (back h)).θ j = _
    rw [← hu]
    change back e (u.θ j) = _
    rw [hj]
    exact Fin.ext (Nat.add_sub_of_le (by omega))

lemma aw_vanish (e : p+r=t) (B : V →ₗ[k] W →ₗ[k] U) (h : a+b=n)
    (hx : Relative (subC π S (front e) V a x)) (hy : Relative (subC π S (back e) W b y))
    (hz : subC π S (front e) V a x = 0 ∨ subC π S (back e) W b y = 0) :
    aw π S B h x y = 0 := by
  funext z
  change _ = (0 : U)
  rw [aw_apply]
  by_cases nx : x (z.face (front h)) = 0
  · rw [nx,map_zero,LinearMap.zero_apply]
  by_cases ny : y (z.face (back h)) = 0
  · rw [ny,map_zero]
  have eq := crossing e h z hx hy nx ny
  exfalso
  rcases hz with hz|hz
  · obtain ⟨u,hu⟩ := front_factor e h z eq.le
    apply nx
    rw [← hu]
    exact congrFun hz u
  · obtain ⟨u,hu⟩ := back_factor e h z eq.ge
    apply ny
    rw [← hu]
    exact congrFun hz u

lemma extend_sub (f : Fin (m+1) →o Fin (t+1)) (hf : Function.Injective f)
    (x : Lift π (S.comp (onDelta f)) n → V) :
    ∃ z, subC π S f V n z = x := by
  have inj : Function.Injective (sub (s := S) (π := π) (n := n) f) := by
    intro a b h
    apply Lift.ext
    · exact OrderHom.ext _ _ (funext fun i => hf (congrArg (fun z => z.θ i) h))
    · have e := congrArg Lift.σ h
      exact e
  refine ⟨Function.extend (sub f) x 0,?_⟩
  funext i
  exact inj.extend_apply x 0 i

lemma front_inj (e : p+r=t) : Function.Injective (front e) :=
  fun _ _ h => by have he := congrArg Fin.val h; exact Fin.ext he

lemma back_inj (e : p+r=t) : Function.Injective (back e) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : p+_ = p+_))

end Lift

end Monodromy.Singular
