module

public import ArbitraryMonodromy.Series

@[expose] public section

/-! Equality of the numbers of variables and equations from the Euler
identity. A positive-step difference is a first difference applied to
a sum of translates. Each cancellation preserves finite support and
strict positivity of the total mass. -/

namespace Monodromy.Hilbert

def window : ℕ → (ℤ → ℤ) → (ℤ → ℤ)
  | 0, _ => 0
  | n+1, f => fun i => window n f i + f (i - n)

lemma first_window (n : ℕ) (f : ℤ → ℤ) :
    diff 1 (window n f) = diff n f := by
  induction n with
  | zero => funext i; simp [diff,window]
  | succ n ih =>
    funext i
    have e := congrFun ih i
    simp only [diff,window,Nat.cast_succ] at e ⊢
    rw [show i - (n+1 : ℤ) = i-1-n by omega]
    omega

variable {f g : ℤ → ℤ} {ws es : List ℤ}

lemma finite_translate (hf : (Function.support f).Finite) (a : ℤ) :
    (Function.support fun i => f (i-a)).Finite := by
  change (Function.support (f ∘ Equiv.subRight a)).Finite
  rw [Function.support_comp_eq_preimage]
  exact hf.preimage (Equiv.subRight a).injective.injOn

lemma finite_steps (hf : (Function.support f).Finite) (l : List ℤ) :
    (Function.support (steps l f)).Finite := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    exact ih ((hf.union (finite_translate hf a)).subset (Function.support_sub _ _))

lemma finite_window (hf : (Function.support f).Finite) (n : ℕ) :
    (Function.support (window n f)).Finite := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    exact (ih.union (finite_translate hf n)).subset (Function.support_add _ _)

lemma total_window (hf : (Function.support f).Finite) (n : ℕ) :
    (∑ᶠ i, window n f i) = n * (∑ᶠ i, f i) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window,Nat.cast_succ]
    rw [finsum_add_distrib (finite_window hf n) (finite_translate hf n),ih]
    have e : (∑ᶠ i, f (i-(n : ℤ))) = ∑ᶠ i, f i := finsum_comp_equiv (Equiv.subRight _)
    rw [e,add_mul,one_mul]

lemma total_nonempty_steps (hf : (Function.support f).Finite) (e : ℤ) (l : List ℤ) :
    (∑ᶠ i, steps (e::l) f i) = 0 := by
  rw [steps,steps_diff]
  have h := finite_steps hf l
  simp only [diff]
  rw [finsum_sub_distrib h (finite_translate h e)]
  exact sub_eq_zero.mpr (finsum_comp_equiv (Equiv.subRight e)).symm

lemma cancel_first (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (eq : diff 1 f = diff 1 g) : f = g := by
  obtain ⟨b,hb⟩ := (hf.union hg).bddBelow
  refine diff_inj (b := b) (by decide) ?_ eq
  intro i hi
  have hn : i ∉ Function.support f ∪ Function.support g := fun h => hi.not_ge (hb h)
  exact (Function.notMem_support.mp (fun h => hn (.inl h))).trans
    (Function.notMem_support.mp (fun h => hn (.inr h))).symm

theorem lengths_of_steps (hw : ∀ i ∈ ws, 0 < i) (he : ∀ i ∈ es, 0 < i)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (pf : 0 < ∑ᶠ i, f i) (pg : 0 < ∑ᶠ i, g i)
    (eq : steps ws f = steps es g) : es.length = ws.length := by
  induction ws generalizing es f g with
  | nil =>
    cases es with
    | nil => rfl
    | cons b es =>
      change f = _ at eq
      rw [eq,total_nonempty_steps hg] at pf
      exact (lt_irrefl _ pf).elim
  | cons a ws ih =>
    cases es with
    | nil =>
      change _ = g at eq
      rw [← eq,total_nonempty_steps hf] at pg
      exact (lt_irrefl _ pg).elim
    | cons b es =>
      have ha := hw a (by simp)
      have hb := he b (by simp)
      have H : steps ws (window a.toNat f) = steps es (window b.toNat g) := by
        apply cancel_first (finite_steps (finite_window hf _) _)
          (finite_steps (finite_window hg _) _)
        rw [← steps_diff,← steps_diff,first_window,first_window,Int.toNat_of_nonneg ha.le,
          Int.toNat_of_nonneg hb.le]
        exact eq
      rw [List.length_cons,List.length_cons]
      apply congrArg Nat.succ
      refine ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
        (fun i hi => he i (List.mem_cons_of_mem _ hi)) (finite_window hf a.toNat)
        (finite_window hg b.toNat) ?_ ?_ H
      · rw [total_window hf,Int.toNat_of_nonneg ha.le]
        exact mul_pos ha pf
      · rw [total_window hg,Int.toNat_of_nonneg hb.le]
        exact mul_pos hb pg

theorem length_eq_of_euler {ws es : List ℤ} {χ : ℤ → ℤ} (hw : ∀ i ∈ ws, 0 < i)
    (he : ∀ i ∈ es, 0 < i) (finite : (Function.support χ).Finite)
    (positive : 0 < ∑ᶠ i, χ i) (eq : steps ws χ = steps es delta) :
    es.length = ws.length := by
  have hz (i) (hi : i ≠ 0) : delta i = 0 := ite_eq_right hi
  have hf : (Function.support delta).Finite :=
    (Set.finite_singleton 0).subset (fun i hi => by
      exact Set.mem_singleton_iff.mpr (by_contra fun hn => hi (hz i hn)))
  refine lengths_of_steps hw he finite hf positive ?_ eq
  rw [finsum_eq_single delta 0 hz]
  simp [delta]

end Monodromy.Hilbert
