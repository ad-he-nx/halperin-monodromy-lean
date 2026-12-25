module

public import ArbitraryMonodromy.Denominators
public import ArbitraryMonodromy.Ordered

@[expose] public section

/-! The Frobenius argument in Lemma 4, including a common exponent for all rows
and all stages. The geometric inputs (localization, conormal sequence and tame
branches) are isolated in Chart and Chart.Relation. -/

namespace Monodromy
open Filter MvPolynomial
variable {ι k T U : Type*} [Field k] [CommRing T] [CommRing U]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {h b : MvPolynomial ι k}
    {G G' : Set (MvPolynomial ι k)} {p : ℕ}

/-- The ring maps used at one stage. Think of ψ as S → T, R as the image of
the local algebra in T, and φ as T → T_red. -/
structure Chart (J : Ideal S) (h : S) (T U : Type*) [CommRing T] [CommRing U] where
  ψ : S →+* T
  R : Subring T
  φ : T →+* U
  base : ∀ a, ψ a ∈ R
  kills : ∀ a ∈ J, ψ a = 0
  contract : ∀ a, (∃ r ∈ R, ψ a = ψ h * r) → a ∈ cut J h
  unit : IsUnit (ψ h)
  clear : Clears R (ψ h)
  nil : ∀ a, φ a = 0 → IsNilpotent a

namespace Chart
variable (C : Chart J h T U)

/-- A finite row identity in the reduction. Terms from h and G may have arbitrary
coefficients. The others have coefficients in the radical of h in the normalization. -/
def Relation (G : Set S) (b : S) : Prop :=
  ∃ (m : ℕ) (f : Fin m → S) (c : Fin m → T),
    (∀ a, f a = h ∨ f a ∈ G ∨ Small C.R (C.ψ h) C.φ (c a)) ∧
    ∀ i, C.φ (C.ψ (pderiv i b)) = ∑ a, C.φ (c a) * C.φ (C.ψ (pderiv i (f a)))

variable [Fintype ι]

/-- Pair a powered row identity with an arbitrary column. -/
lemma pair {m : ℕ} (f : Fin m → S) (c : Fin m → T) (q : ℕ)
    (eq : ∀ i, C.ψ (pderiv i b) ^ q = ∑ a, c a ^ q * C.ψ (pderiv i (f a)) ^ q)
    (W : ι → S) :
    C.ψ (row q b W) = ∑ a, c a ^ q * C.ψ (row q (f a) W) := by
  simp only [row, map_sum, map_mul, map_pow, eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [Fintype ι] in
lemma sum_multiple {m : ℕ} (g : Fin m → T)
    (hg : ∀ a, ∃ r ∈ C.R, g a = C.ψ h * r) :
    ∃ r ∈ C.R, ∑ a, g a = C.ψ h * r := by
  choose r hr he using hg
  exact ⟨∑ a, r a, C.R.sum_mem fun a _ => hr a, by simp only [he, Finset.mul_sum]⟩

/-- Only finitely many kernel elements must be killed, one per coordinate. -/
theorem eventually_row (p : ℕ) [ExpChar T p] (hp : 1 < p) (rel : C.Relation G b) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ι → S, row (p ^ n) h W ∈ J →
      (∀ a ∈ G, row (p ^ n) a W ∈ J) → row (p ^ n) b W ∈ cut J h := by
  obtain ⟨m, f, c, hc, eq⟩ := rel
  have powered : ∀ᶠ n : ℕ in atTop, ∀ i,
      C.ψ (pderiv i b) ^ p ^ n = ∑ a, c a ^ p ^ n * C.ψ (pderiv i (f a)) ^ p ^ n := by
    apply eventually_all.mpr
    intro i
    let x := C.ψ (pderiv i b)
    let y := ∑ a, c a * C.ψ (pderiv i (f a))
    have err : C.φ (x - y) = 0 := by
      simp only [x, y, map_sub, map_sum, map_mul, eq i, sub_self]
    obtain ⟨l, hl⟩ := C.nil _ err
    filter_upwards [eventually_ge_atTop l] with n hn
    have hz : iterateFrobenius T p n (x - y) = 0 :=
      pow_eq_zero_of_le (hn.trans (Nat.lt_pow_self hp).le) hl
    rw [map_sub, sub_eq_zero] at hz
    simpa only [x, y, map_sum, map_mul, iterateFrobenius_def] using hz
  have coeffs : ∀ᶠ n : ℕ in atTop, ∀ a, f a = h ∨ f a ∈ G ∨
      ∃ r ∈ C.R, c a ^ p ^ n = C.ψ h * r := by
    apply eventually_all.mpr
    intro a
    rcases hc a with ha | ha | ha
    · exact Eventually.of_forall fun _ => Or.inl ha
    · exact Eventually.of_forall fun _ => Or.inr (Or.inl ha)
    · obtain ⟨l, hl⟩ := eventually_atTop.1 (ha.eventually (C.base _) C.unit C.clear C.nil)
      filter_upwards [eventually_ge_atTop l] with n hn
      exact Or.inr (Or.inr (hl _ (hn.trans (Nat.lt_pow_self hp).le)))
  filter_upwards [powered, coeffs] with n hn hc'
  intro W hh hG
  apply C.contract
  rw [C.pair f c _ hn W]
  apply C.sum_multiple
  intro a
  rcases hc' a with ha | ha | ⟨r, hr, he⟩
  · rw [ha, C.kills _ hh]
    exact ⟨0, C.R.zero_mem, by simp⟩
  · rw [C.kills _ (hG _ ha)]
    exact ⟨0, C.R.zero_mem, by simp⟩
  · exact ⟨_, C.R.mul_mem hr (C.base _), by rw [he, mul_assoc]⟩

theorem eventually_step (p : ℕ) [ExpChar T p] (hp : 1 < p) (fin : G'.Finite)
    (rel : ∀ b ∈ G', C.Relation G b) :
    ∀ᶠ n : ℕ in atTop, BranchStep (p ^ n) J h G G' := by
  have he := (eventually_all_finite fin).2 fun b hb => C.eventually_row p hp (rel b hb)
  filter_upwards [he] with n hn
  exact fun W hh hG b hb => hn b hb W hh hG

end Chart

/-- Use a single q for the entire division, even when every stage uses a different
local ring. The filter proof avoids the need for a bound uniform in the presentation. -/
theorem eventually_family [Fintype ι] (F : List S) (G : List S → Set S) (p : ℕ)
    (stages : ∀ l h r, F = l ++ h :: r →
      ∀ᶠ n : ℕ in atTop, BranchStep (p ^ n) (Ideal.ofList l) h (G l) (G (l ++ [h]))) :
    ∀ᶠ n : ℕ in atTop, BranchFamily F G (p ^ n) := by
  suffices ∀ xs ys, F = xs ++ ys → ∀ᶠ n : ℕ in atTop, ∀ l h r, ys = l ++ h :: r →
      BranchStep (p ^ n) (Ideal.ofList (xs ++ l)) h (G (xs ++ l)) (G (xs ++ l ++ [h])) by
    simpa [BranchFamily] using this [] F rfl
  intro xs ys
  induction ys generalizing xs with
  | nil => intro _; simp
  | cons a ys ih =>
    intro he
    filter_upwards [stages xs a ys he, ih (xs ++ [a]) (by simp [he])] with n hn hi
    intro l h r e
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      simpa [← e.1] using hn
    | cons b l =>
      simp only [List.cons_append, List.cons.injEq] at e
      simpa [e.1] using hi l h r e.2

end Monodromy
