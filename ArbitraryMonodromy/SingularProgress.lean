module

public import ArbitraryMonodromy.SingularAdvance

@[expose] public section

/-! Advancing to the end of one time interval covered by finitely
many bundle charts. A subordinate bump function equals one locally at
each parameter, so one pass through the charts suffices. -/

noncomputable section
namespace Monodromy.Singular.Fib.Atlas
open Bundle (Trivialization)
open Set
open scoped unitInterval
universe u v w z r

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {F : Type u} [TopologicalSpace F] {A : Type z} [TopologicalSpace A]
    {π : C(Y,X)} {G : C(I × A,X)} {f : C(A,Y)}
    {J : Type r} {a b : I}

def step (p : C(A,I)) (b : I) (β : BumpCovering J A univ) (j : J) : C(A,I) where
  toFun x := max (p x) (min b ⟨β j x,β.nonneg _ _,β.le_one _ _⟩)

lemma step_bounds (p : C(A,I)) (β : BumpCovering J A univ) (j : J)
    (x : A) (hx : p x ∈ Icc a b) : step p b β j x ∈ Icc a b :=
  ⟨hx.1.trans (le_max_left _ _),max_le hx.2 (min_le_left _ _)⟩

lemma step_zero (p : C(A,I)) (b : I) (β : BumpCovering J A univ) (j : J)
    (x : A) (hx : x ∉ tsupport (β j)) : p x = step p b β j x := by
  have he : (⟨β j x,β.nonneg _ _,β.le_one _ _⟩ : I) = 0 :=
    Subtype.ext (image_eq_zero_of_notMem_tsupport (f := β j) hx)
  exact (max_eq_left ((min_le_right b _).trans (he.le.trans (show (0:I) ≤ p x from
    unitInterval.nonneg _)))).symm

lemma step_one (p : C(A,I)) (β : BumpCovering J A univ) (j : J)
    (x : A) (hx : p x ≤ b) (hβ : β j x = 1) : step p b β j x = b := by
  have he : (⟨β j x,β.nonneg _ _,β.le_one _ _⟩ : I) = 1 := Subtype.ext hβ
  change max (p x) (min b ⟨β j x,β.nonneg _ _,β.le_one _ _⟩) = b
  rw [he,min_eq_left (show b ≤ (1:I) from unitInterval.le_one _),max_eq_right hx]

lemma Reached.interval [Fintype J] [NormalSpace A]
    (start : Reached π G f (ContinuousMap.const A a)) (le : a ≤ b)
    (e : J → Trivialization F π) (U : J → Set A)
    (op : ∀ j, IsOpen (U j)) (cov : univ ⊆ ⋃ j, U j)
    (ok : ∀ j t, t ∈ Icc a b → ∀ x ∈ U j, G (t,x) ∈ (e j).baseSet) :
    Reached π G f (ContinuousMap.const A b) := by
  classical
  obtain ⟨β,sub⟩ := BumpCovering.exists_isSubordinate_of_locallyFinite
    isClosed_univ U op (locallyFinite_of_finite U) cov
  have progress (s : Finset J) :
      ∃ p : C(A,I), Reached π G f p ∧ (∀ x, p x ∈ Icc a b) ∧
        ∀ j ∈ s, ∀ x, β j x = 1 → p x = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,start,fun _ => ⟨le_rfl,le⟩,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨p,hp,bounds,done⟩ := ih
      have hq (x) := step_bounds p β j x (bounds x)
      refine ⟨step p b β j,hp.advance (e j) (op j) (isClosed_tsupport (β j)) (sub j)
        (fun x hx => ok j _ (bounds x) _ hx) (fun x hx => ok j _ (hq x) _ hx)
        (step_zero _ _ _ _),hq,?_⟩
      intro i hi x hx
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact step_one p β i x (bounds x).2 hx
      · exact le_antisymm (hq x).2 ((done i hi x hx).ge.trans (le_max_left _ _))
  obtain ⟨p,hp,_,done⟩ := progress Finset.univ
  have ep : p = ContinuousMap.const A b :=
    ContinuousMap.ext fun x => done _ (Finset.mem_univ _) x (β.ind_apply x (mem_univ _))
  exact ep ▸ hp

end Monodromy.Singular.Fib.Atlas
