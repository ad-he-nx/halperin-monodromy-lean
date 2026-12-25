module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Finite differences encode multiplication by 1 - z^e on a Hilbert series.
A compactly supported sequence satisfying the complete-intersection identity
is symmetric. The argument works on functions on ℤ, with no division of
formal power series.
-/

namespace Monodromy.Hilbert

def diff (e : ℤ) (f : ℤ → ℤ) (i : ℤ) : ℤ := f i - f (i - e)

def steps : List ℤ → (ℤ → ℤ) → (ℤ → ℤ)
  | [], f => f
  | e :: l, f => steps l (diff e f)

def flip (m : ℤ) (f : ℤ → ℤ) (i : ℤ) : ℤ := f (m - i)

def delta (i : ℤ) : ℤ := if i = 0 then 1 else 0

lemma diff_comm (e t : ℤ) (f : ℤ → ℤ) : diff e (diff t f) = diff t (diff e f) := by
  funext i
  simp only [diff, sub_right_comm i e t]
  ring

lemma steps_diff (l : List ℤ) (e : ℤ) (f : ℤ → ℤ) :
    steps l (diff e f) = diff e (steps l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [steps, diff_comm a e, ih, steps]

lemma commute (l r : List ℤ) (f : ℤ → ℤ) : steps l (steps r f) = steps r (steps l f) := by
  induction r generalizing f with
  | nil => rfl
  | cons a r ih => rw [steps, ih, steps_diff, steps]

lemma steps_neg (l : List ℤ) (f : ℤ → ℤ) : steps l (-f) = -steps l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have e : diff a (-f) = -diff a f := by funext i; simp [diff]; ring
    rw [steps, e, ih, steps]

lemma steps_flip (l : List ℤ) (m : ℤ) (f : ℤ → ℤ) (i : ℤ) :
    steps l (flip m f) i = (-1 : ℤ)^l.length * steps l f (m + l.sum - i) := by
  induction l generalizing f m with
  | nil => simp [steps, flip]
  | cons a l ih =>
    have e : diff a (flip m f) = -flip (m+a) (diff a f) := by
      funext j
      simp only [diff, flip, Pi.neg_apply]
      rw [show m - (j - a) = m+a-j by omega, show m+a-j-a = m-j by omega]
      ring
    rw [steps, e, steps_neg, Pi.neg_apply, ih, List.length_cons, List.sum_cons,
      steps, ← add_assoc, pow_succ]
    ring

lemma diff_inj {f g : ℤ → ℤ} {e b : ℤ} (pos : 0 < e)
    (lo : ∀ i < b, f i = g i) (eq : diff e f = diff e g) : f = g := by
  have H (n : ℕ) : ∀ i < b + n, f i = g i := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro i hi
      have h := congrFun eq i
      unfold diff at h
      rw [ih (i-e) (by omega)] at h
      omega
  exact funext fun i => H ((i-b).toNat+1) i (by omega)

lemma steps_inj {f g : ℤ → ℤ} {l : List ℤ} {b : ℤ}
    (pos : ∀ e ∈ l, 0 < e) (lo : ∀ i < b, f i = g i)
    (eq : steps l f = steps l g) : f = g := by
  induction l generalizing f g with
  | nil => exact eq
  | cons a l ih =>
    have ha := pos a (by simp)
    apply diff_inj ha lo
    apply ih (fun e h => pos e (List.mem_cons_of_mem _ h)) _ eq
    intro i hi
    rw [diff, diff, lo i hi, lo (i-a) (by omega)]

theorem symmetry {f : ℤ → ℤ} {es ws : List ℤ}
    (len : es.length = ws.length) (pos : ∀ w ∈ ws, 0 < w)
    (lo : ∀ i < 0, f i = 0) (hi : ∃ t, ∀ i > t, f i = 0)
    (eq : steps ws f = steps es delta) :
    ∀ i, f i = f (es.sum - ws.sum - i) := by
  obtain ⟨t, ht⟩ := hi
  let m := es.sum - ws.sum
  suffices f = flip m f from congrFun this
  apply steps_inj (b := min 0 (m-t)) pos
  · intro i h
    rw [lo i (by omega), flip, ht _ (by omega)]
  · have hδ : flip 0 delta = delta := by funext i; simp [flip, delta]
    funext i
    rw [steps_flip, eq, show m + ws.sum = es.sum by unfold m; omega, ← len]
    have H := steps_flip es 0 delta i
    rwa [hδ, zero_add] at H

end Monodromy.Hilbert
