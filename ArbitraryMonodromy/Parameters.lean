module

public import ArbitraryMonodromy.Tests

@[expose] public section

/-!
Freeness over the remaining parameters. The polynomial ring of the tail
is constructed one variable at a time. Independent lifts modulo h stay
independent over R[X] by taking constant terms and cancelling h. This
part uses no choice of grading.
-/

noncomputable section
namespace Monodromy.Parameters
open Polynomial
variable {R S β : Type*} [CommRing R] [CommRing S] [Fintype β]
    {J : Ideal S} {h : S} {p : R →+* S} {b : β → S}

def adjoin (p : R →+* S) (h : S) : R[X] →+* S := eval₂RingHom p h

@[simp] lemma adjoin_C (p : R →+* S) (h : S) (a : R) : adjoin p h (C a) = p a :=
  eval₂_C _ _

@[simp] lemma adjoin_X (p : R →+* S) (h : S) : adjoin p h X = h := eval₂_X _ _

lemma expand (p : R →+* S) (h : S) (f : R[X]) :
    adjoin p h f = h * adjoin p h f.divX + p (f.coeff 0) := by
  conv => lhs; rw [← X_mul_divX_add f, map_add, map_mul, adjoin_X, adjoin_C]

def combine (p : R →+* S) (b : β → S) (c : β → R) : S := ∑ i, p (c i) * b i

lemma combine_add (p : R →+* S) (b : β → S) (c d : β → R) :
    combine p b (c + d) = combine p b c + combine p b d := by
  simp only [combine, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma combine_smul (p : R →+* S) (b : β → S) (a : R) (c : β → R) :
    combine p b (a • c) = p a * combine p b c := by
  simp only [combine, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

lemma expand_sum (p : R →+* S) (h : S) (b : β → S) (c : β → R[X]) :
    combine (adjoin p h) b c =
      h * combine (adjoin p h) b (fun i => (c i).divX) +
      combine p b (fun i => (c i).coeff 0) := by
  unfold combine
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand p h (c i), add_mul, mul_assoc]

structure Free (J : Ideal S) (p : R →+* S) (b : β → S) : Prop where
  independent : ∀ c, combine p b c ∈ J → ∀ i, c i = 0
  spans : ∀ z, ∃ c, z - combine p b c ∈ J

lemma Free.regular [IsDomain R] (H : Free J p b) {r : R} (ne : r ≠ 0) :
    RegularMod J (p r) := by
  intro z hz
  obtain ⟨c, hc⟩ := H.spans z
  have hm := J.mul_mem_left (p r) hc
  rw [mul_sub] at hm
  have hl : combine p b (r • c) ∈ J := by
    rw [combine_smul]
    simpa only [sub_sub_cancel] using J.sub_mem hz hm
  have he : c = 0 := funext fun i => (mul_eq_zero.mp
    (show r * c i = 0 from H.independent _ hl i)).resolve_left ne
  simpa [he, combine] using hc

lemma Free.constant (H : Free (cut J h) p b)
    {c : β → R[X]} (hc : combine (adjoin p h) b c ∈ J) : ∀ i, (c i).coeff 0 = 0 := by
  apply H.independent (fun i => (c i).coeff 0)
  rw [expand_sum] at hc
  have hs := le_cut J h hc
  have hm := (cut J h).mul_mem_right (combine (adjoin p h) b (fun i => (c i).divX)) (mem_cut J h)
  simpa only [add_sub_cancel_left] using (cut J h).sub_mem hs hm

lemma Free.peel (H : Free (cut J h) p b) (reg : RegularMod J h)
    {c : β → R[X]} (hc : combine (adjoin p h) b c ∈ J) :
    combine (adjoin p h) b (fun i => (c i).divX) ∈ J := by
  have he := H.constant hc
  rw [expand_sum, show combine p b (fun i => (c i).coeff 0) = 0 by simp [combine, he],
    add_zero] at hc
  exact reg _ hc

theorem Free.lift_independent (H : Free (cut J h) p b) (reg : RegularMod J h)
    (c : β → R[X]) (hc : combine (adjoin p h) b c ∈ J) : ∀ i, c i = 0 := by
  intro i
  ext n
  rw [coeff_zero]
  induction n generalizing c with
  | zero => exact H.constant hc i
  | succ n => exact (coeff_divX (p := c i) (n := n)).symm.trans (by
      rename_i ih
      exact ih _ (H.peel reg hc))

end Monodromy.Parameters
