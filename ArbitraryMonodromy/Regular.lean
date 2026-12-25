module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Regularity calculations for §4. All cancellation happens in ideals of the polynomial
ring, so there is no assumption that intermediate quotients are reduced or domains.
-/

namespace Monodromy

variable {R : Type*} [CommRing R]

/-- Add one equation to an ideal. -/
def cut (J : Ideal R) (x : R) : Ideal R := Ideal.span {x} ⊔ J

variable {J : Ideal R} {x y z : R}

lemma le_cut (J : Ideal R) (x : R) : J ≤ cut J x := le_sup_right

lemma mem_cut (J : Ideal R) (x : R) : x ∈ cut J x :=
  (show Ideal.span {x} ≤ cut J x from le_sup_left) (Ideal.mem_span_singleton_self x)

lemma cut_comm (J : Ideal R) (x y : R) : cut (cut J x) y = cut (cut J y) x := by
  unfold cut
  exact sup_left_comm ..

lemma cut_iff : z ∈ cut J x ↔ ∃ a : R, z - x * a ∈ J := by
  rw [cut, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, by rwa [mul_comm x, add_sub_cancel_left]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, _, ha, by ring⟩

lemma cut_pow_le (J : Ideal R) (x : R) {n : ℕ} (hn : 0 < n) :
    cut J (x ^ n) ≤ cut J x :=
  sup_le ((Ideal.span_le.trans Set.singleton_subset_iff).mpr
    ((cut J x).pow_mem_of_mem (mem_cut J x) _ hn)) (le_cut _ _)

/-- Regularity of multiplication by x on R/J. -/
def RegularMod (J : Ideal R) (x : R) : Prop := ∀ z, x * z ∈ J → z ∈ J

lemma RegularMod.pow (h : RegularMod J x) (n : ℕ) : RegularMod J (x ^ n) := by
  induction n with
  | zero => intro z hz; simpa using hz
  | succ n ih =>
    intro z hz
    rw [pow_succ', mul_assoc] at hz
    exact ih _ (h _ hz)

/-- Move the first non-zero-divisor past the second. -/
lemma RegularMod.move (hx : RegularMod J x) (hy : RegularMod (cut J x) y) :
    RegularMod (cut J y) x := by
  intro z hz
  obtain ⟨a, ha⟩ := cut_iff.mp hz
  have ha' : y * a ∈ cut J x := cut_iff.mpr ⟨z, by simpa using J.neg_mem ha⟩
  obtain ⟨b, hb⟩ := cut_iff.mp (hy _ ha')
  refine cut_iff.mpr ⟨b, hx _ ?_⟩
  convert J.add_mem ha (J.mul_mem_left y hb) using 1
  ring

/-- Thicken the first equation without destroying regularity of the second. -/
lemma RegularMod.thicken (hx : RegularMod J x) (hy : RegularMod (cut J x) y) (n : ℕ) :
    RegularMod (cut J (x ^ n)) y := by
  induction n with
  | zero =>
    intro z _
    exact cut_iff.mpr ⟨z, by simp⟩
  | succ n ih =>
    intro z hz
    obtain ⟨b, hb⟩ := cut_iff.mp (hy z (cut_pow_le _ _ (Nat.succ_pos n) hz))
    obtain ⟨a, ha⟩ := cut_iff.mp hz
    have hc : y * b ∈ cut J (x ^ n) := by
      refine cut_iff.mpr ⟨a, hx _ ?_⟩
      rw [pow_succ] at ha
      convert J.sub_mem ha (J.mul_mem_left y hb) using 1
      ring
    obtain ⟨c, hc'⟩ := cut_iff.mp (ih _ hc)
    refine cut_iff.mpr ⟨c, ?_⟩
    rw [pow_succ]
    convert J.add_mem hb (J.mul_mem_left x hc') using 1
    ring

/-- The annihilator calculation needed after maximal division. -/
lemma RegularMod.cancel_truncated (hx : RegularMod J x) {ν q : ℕ} (hlt : ν < q)
    (hz : x ^ ν * z ∈ cut J (x ^ q)) : z ∈ cut J x := by
  obtain ⟨a, ha⟩ := cut_iff.mp hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  apply cut_pow_le J x (show 0 < k by omega)
  refine cut_iff.mpr ⟨a, hx.pow ν _ ?_⟩
  rwa [mul_sub, ← mul_assoc, ← pow_add]

/-- A recursive form of a weakly regular sequence on R/J. -/
def RegularTail : Ideal R → List R → Prop
  | _, [] => True
  | J, h :: fs => RegularMod J h ∧ RegularTail (cut J h) fs

namespace RegularTail

variable {fs : List R}

lemma of_weak (hw : RingTheory.Sequence.IsWeaklyRegular R fs) :
    RegularTail ⊥ fs := by
  suffices ∀ (ls rs : List R), fs = ls ++ rs → RegularTail (Ideal.ofList ls) rs by
    simpa using this [] fs rfl
  intro ls rs
  induction rs generalizing ls with
  | nil => exact fun _ => trivial
  | cons x rs ih =>
    intro eq
    constructor
    · subst fs
      have h := hw.regular_mod_prev ls.length (by simp)
      simp only [List.take_left, List.getElem_append_right (by rfl : ls.length ≤ ls.length),
        Nat.sub_self, List.getElem_cons_zero, isSMulRegular_quotient_iff_mem_of_smul_mem] at h
      change ∀ a, x * a ∈ Ideal.ofList ls * ⊤ → a ∈ Ideal.ofList ls * ⊤ at h
      rwa [Ideal.mul_top] at h
    · have h := ih (ls ++ [x]) (by simp [eq])
      simpa [Ideal.ofList_singleton, cut, sup_comm] using h

lemma thicken (hx : RegularMod J x) (ht : RegularTail (cut J x) fs) (q : ℕ) :
    RegularTail (cut J (x ^ q)) fs := by
  induction fs generalizing J with
  | nil => trivial
  | cons y fs ih =>
    obtain ⟨hy, ht⟩ := ht
    refine ⟨hx.thicken hy q, ?_⟩
    rw [cut_comm] at ht ⊢
    exact ih (hx.move hy) ht

lemma powers (ht : RegularTail J fs) (q : ℕ) :
    RegularTail J (fs.map (· ^ q)) := by
  induction fs generalizing J with
  | nil => trivial
  | cons x fs ih =>
    obtain ⟨hx, ht⟩ := ht
    exact ⟨hx.pow q, ih (thicken hx ht q)⟩

lemma move (hx : RegularMod J x) (ht : RegularTail (cut J x) fs) :
    RegularMod (Ideal.ofList fs ⊔ J) x := by
  induction fs generalizing J with
  | nil => simpa
  | cons y fs ih =>
    obtain ⟨hy, ht⟩ := ht
    rw [cut_comm] at ht
    rw [Ideal.ofList_cons, sup_comm (Ideal.span {y}), sup_assoc]
    exact ih (hx.move hy) ht

end RegularTail
end Monodromy
