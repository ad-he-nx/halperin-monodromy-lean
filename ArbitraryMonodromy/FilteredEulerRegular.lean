module

public import ArbitraryMonodromy.FilteredEulerLength

@[expose] public section

/-! Regularity detected by the formal Euler series. Compare the actual
Hilbert series after each equation with the sequence of formal differences.
At a first degree of disagreement, the actual excess is nondecreasing
through the list. Equality at the last stage therefore forces equality
at every stage, including the recurrence detecting a nonzerodivisor. -/

namespace Monodromy.Hilbert
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)}
    {F : List (MvPolynomial ι k × ℤ)} {f : ℤ → ℤ}

def EulerMatches (w : ι → ℤ) (F : List (S × ℤ)) : Prop :=
  ∀ a ∈ F, 0 < a.2 ∧ IsWeightedHomogeneous w a.1 a.2

def EulerSame (w : ι → ℤ) (I : Ideal S) (F : List (S × ℤ)) (f : ℤ → ℤ) (d : ℤ) :=
  ∀ n : ℕ, series w (joinList I ((F.take n).map Prod.fst)) d =
    steps ((F.take n).map Prod.snd) f d

lemma EulerSame.start {d : ℤ} (h : EulerSame w I F f d) : series w I d = f d := by
  simpa only [List.take_zero,List.map_nil,join_nil,steps] using h 0

lemma EulerSame.tail {d : ℤ} {x : S × ℤ} (h : EulerSame w I (x :: F) f d) :
    EulerSame w (cut I x.1) F (diff x.2 f) d := by
  intro n
  simpa only [List.take_succ_cons,List.map_cons,join_cons,steps] using h (n+1)

lemma below_steps {es : List ℤ} (lo : ∀ i < 0, f i = 0)
    (pos : ∀ e ∈ es, 0 < e) : ∀ d < 0, steps es f d = 0 := by
  induction es generalizing f with
  | nil => exact lo
  | cons e es ih =>
    have he := pos e (by simp)
    exact ih (f := diff e f) (fun i hi => by rw [diff,lo i hi,lo (i-e) (by omega),sub_zero])
      (fun a ha => pos a (List.mem_cons_of_mem _ ha))

variable [Fintype ι]

lemma compare_euler_at (hw : ∀ i, 0 < w i) (gi : GradedIdeal w I)
    (hh : EulerMatches w F) (d : ℤ) (lower : ∀ a < d, EulerSame w I F f a)
    (start : f d ≤ series w I d)
    (last : series w (joinList I (F.map Prod.fst)) d ≤ steps (F.map Prod.snd) f d) :
    EulerSame w I F f d := by
  induction F generalizing I f with
  | nil =>
    simp only [List.map_nil,join_nil,steps] at last
    intro n
    simpa only [List.take_nil,List.map_nil,join_nil,steps] using le_antisymm last start
  | cons x F ih =>
    obtain ⟨he,hx⟩ := hh x (by simp)
    have recur := recurrence hw gi hx d
    have same := (lower (d-x.2) (by omega)).start
    have le : diff x.2 f d ≤ series w (cut I x.1) d := by
      unfold series at same start ⊢
      unfold diff
      omega
    rw [List.map_cons,List.map_cons,join_cons,steps] at last
    have H := ih (gi.cut hx) (fun a ha => hh a (List.mem_cons_of_mem _ ha))
      (fun a ha => (lower a ha).tail) le last
    intro n
    cases n with
    | zero =>
      have next := H.start
      simp only [List.take_zero,List.map_nil,join_nil,steps]
      unfold series at same start next ⊢
      unfold diff at next
      omega
    | succ n => simpa only [List.take_succ_cons,List.map_cons,join_cons,steps] using H n

lemma compare_euler_all (hw : ∀ i, 0 < w i) (hh : EulerMatches w F)
    (last : series w (Ideal.ofList (F.map Prod.fst)) =
      steps (F.map Prod.snd) (series w (⊥ : Ideal S))) :
    ∀ d, EulerSame w (⊥ : Ideal S) F (series w (⊥ : Ideal S)) d := by
  have H (n : ℕ) : ∀ d : ℤ, d < n →
      EulerSame w (⊥ : Ideal S) F (series w (⊥ : Ideal S)) d := by
    induction n with
    | zero =>
      intro d hd i
      rw [Nat.cast_zero] at hd
      rw [below hw _ d hd,below_steps (below hw _) _ d hd]
      intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact (hh a (List.mem_of_mem_take ha)).1
    | succ n ih =>
      intro d hd
      apply compare_euler_at hw (graded_bot _) hh
      · intro a ha; exact ih a (by omega)
      · exact le_rfl
      · simpa only [joinList,sup_bot_eq] using (congrFun last d).le
  exact fun d => H (d.toNat+1) d (by omega)

lemma regular_of_euler_same (hw : ∀ i, 0 < w i) (gi : GradedIdeal w I)
    (hh : EulerMatches w F) (same : ∀ d, EulerSame w I F f d) :
    RegularTail I (F.map Prod.fst) := by
  induction F generalizing I f with
  | nil => trivial
  | cons x F ih =>
    obtain ⟨_,hx⟩ := hh x (by simp)
    refine ⟨(regular_iff hw gi hx).mpr ?_,?_⟩
    · intro d
      have h := (same d).tail.start
      rw [diff,← (same d).start,← (same (d-x.2)).start] at h
      unfold series at h
      omega
    · exact ih (gi.cut hx) (fun a ha => hh a (List.mem_cons_of_mem _ ha))
        (fun d => (same d).tail)

theorem regular_of_euler (hw : ∀ i, 0 < w i) (F : List (MvPolynomial ι k × ℤ))
    (hh : ∀ f ∈ F, 0 < f.2 ∧ IsWeightedHomogeneous w f.1 f.2)
    (eq : series w (Ideal.ofList (F.map Prod.fst)) =
      steps (F.map Prod.snd) (series w (⊥ : Ideal (MvPolynomial ι k)))) :
    RegularTail ⊥ (F.map Prod.fst) :=
  regular_of_euler_same hw (graded_bot _) hh (compare_euler_all hw hh eq)

end Monodromy.Hilbert
