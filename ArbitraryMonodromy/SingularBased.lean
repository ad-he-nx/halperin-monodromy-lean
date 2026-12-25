module

public import ArbitraryMonodromy.SingularBundle

@[expose] public section

/-! On a path-connected base, one presentation of the graded cohomology
at a single fibre suffices. The resulting copies of the graded algebra
carry the action obtained using paths to the basepoint. -/

noncomputable section
namespace Monodromy.Singular.Fib.Model
open LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {Y : Type z} [TopologicalSpace Y]
    {A : Type u} [CommRing A] [Algebra k A]

lemma pull_embed (M : Model k E A) (e : ∀ n : ℕ, H k Y n ≃ₗ[k] H k E n)
    (mul : ∀ {i j : ℕ} (x : H k Y i) (y : H k Y j),
      e (i+j) (cupH x y) = cupH (e i x) (e j y)) (n : ℕ) (u : H k Y n) :
    (M.pull e mul).embed n u = M.embed n (e n u) :=
  congrArg M.equiv (onTotal_single e n u)

lemma pull_grade (M : Model k E A) (e : ∀ n : ℕ, H k Y n ≃ₗ[k] H k E n)
    (mul : ∀ {i j : ℕ} (x : H k Y i) (y : H k Y j),
      e (i+j) (cupH x y) = cupH (e i x) (e j y)) :
    (M.pull e mul).grade = M.grade := by
  funext i
  cases i with
  | negSucc i => rfl
  | ofNat i =>
    apply Submodule.ext
    intro x
    change x ∈ ((M.pull e mul).embed i).range ↔ x ∈ (M.embed i).range
    simp only [LinearMap.mem_range,pull_embed]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := (e i).surjective u
      exact ⟨v,rfl⟩

variable [PathConnectedSpace X] (π : C(E,X)) (h : Condition k π) (b : X)
    (M : Model k (fibre π b) A)

def extend : Bundle π k (fun _ => A) :=
  fun x => M.pull (h.move (path b x).inv) (h.move_cup _)

lemma extend_grade (x : FundamentalGroupoid X) :
    ((extend π h b M).toFibre h).grade x = M.grade :=
  M.pull_grade (h.move (path b x).inv) (h.move_cup _)

end Monodromy.Singular.Fib.Model
