module

public import ArbitraryMonodromy.LiftAW

@[expose] public section

/-! A nonzero Alexander–Whitney term must split over the common vertex of the base faces. -/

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

lemma via_face (z : Lift π S n) (f : Fin (m+1) →o Fin (t+1))
    (g : Fin (n+1) →o Fin (m+1)) (eq : f.comp g = z.θ) :
    ∃ a : Lift π (S.comp (onDelta f)) n, sub f a = z := by
  refine ⟨⟨g,z.σ,?_⟩,Lift.ext eq rfl⟩
  rw [z.eqn,← eq,onDelta_comp]
  rfl

lemma front_factor (e : p+r=t) (h : a+b=n) (z : Lift π S n)
    (le : (z.θ (front h (Fin.last a))).val ≤ p) :
    ∃ u, sub (s := S) (front e) u = z.face (front h) := by
  have H (i : Fin (a+1)) : (z.θ (front h i)).val ≤ p :=
    le_trans (show (z.θ (front h i)).val ≤ (z.θ (front h (Fin.last a))).val from
      z.θ.monotone ((front h).monotone (Fin.le_last _))) le
  exact via_face _ _ ⟨fun i => ⟨_,Nat.lt_succ_of_le (H i)⟩,
    fun _ _ he => z.θ.monotone ((front h).monotone he)⟩ (by ext; rfl)

lemma back_factor (e : p+r=t) (h : a+b=n) (z : Lift π S n)
    (le : p ≤ (z.θ (front h (Fin.last a))).val) :
    ∃ u, sub (s := S) (back e) u = z.face (back h) := by
  have H (i : Fin (b+1)) : p ≤ (z.θ (back h i)).val :=
    le_trans le (show (z.θ (front h (Fin.last a))).val ≤ (z.θ (back h i)).val from
      z.θ.monotone (show front h (Fin.last a) ≤ back h i from Nat.le_add_right _ _))
  apply via_face _ _ (⟨fun i => ⟨(z.θ (back h i)).val-p,by have := (z.θ (back h i)).isLt; omega⟩,
    fun _ _ he => Nat.sub_le_sub_right (z.θ.monotone ((back h).monotone he)) p⟩)
  ext i
  exact Nat.add_sub_of_le (H i)

lemma crossing (e : p+r=t) (h : a+b=n) (z : Lift π S n)
    (hx : Relative (subC π S (front e) V a x)) (hy : Relative (subC π S (back e) W b y))
    (nx : x (z.face (front h)) ≠ 0) (ny : y (z.face (back h)) ≠ 0) :
    (z.θ (front h (Fin.last a))).val = p := by
  rcases lt_trichotomy (z.θ (front h (Fin.last a))).val p with lt | eq | gt
  · obtain ⟨u,hu⟩ := front_factor e h z lt.le
    have sur : Function.Surjective u.θ := by
      by_contra hn
      apply nx
      rw [← hu]
      exact hx u hn
    obtain ⟨i,hi⟩ := sur (Fin.last p)
    have hh : (z.θ (front h i)).val = p := by
      change ((z.face (front h)).θ i).val = _
      rw [← hu]
      exact congrArg Fin.val hi
    have := z.θ.monotone ((front h).monotone (Fin.le_last i))
    omega
  · exact eq
  · obtain ⟨u,hu⟩ := back_factor e h z gt.le
    have sur : Function.Surjective u.θ := by
      by_contra hn
      apply ny
      rw [← hu]
      exact hy u hn
    obtain ⟨i,hi⟩ := sur 0
    have hh : (z.θ (back h i)).val = p := by
      change ((z.face (back h)).θ i).val = _
      rw [← hu]
      change (back e (u.θ i)).val = _
      rw [hi,back_val]
      rfl
    have := z.θ.monotone (show front h (Fin.last a) ≤ back h i from Nat.le_add_right _ _)
    omega

end Lift

end Monodromy.Singular
