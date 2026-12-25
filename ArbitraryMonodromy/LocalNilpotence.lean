module

public import ArbitraryMonodromy.Derivations

@[expose] public section

/-!
Weight-zero lifts without a basis change on the variables. If D^N = 0 on the
quotient, δ^N Xᵢ is a relation of the original weight. Minimality makes it a
polynomial in strictly lighter variables. Induction therefore proves local
nilpotence of *any* weight-preserving polynomial lift.
-/

noncomputable section
namespace Monodromy
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {d : ℤ}
    {f : MvPolynomial ι k}

/-- Absence of linear terms in the defining ideal. -/
def Minimal (I : Ideal S) : Prop :=
  ∀ f ∈ I, ∀ i, f.coeff (Finsupp.single i 1) = 0

lemma weight_pos (hw : ∀ i, 0 < w i) {a : ι →₀ ℕ} (h : a ≠ 0) :
    0 < Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  apply Finsupp.sum_pos _ h
  intro i hi
  rw [nsmul_eq_mul]
  exact mul_pos ((Nat.cast_pos (α := ℤ)).mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))) (hw i)

lemma Minimal.lighter (mi : Minimal I) (hw : ∀ i, 0 < w i) (hf : f ∈ I)
    (hd : IsWeightedHomogeneous w f d) {a : ι →₀ ℕ} (ha : a ∈ f.support)
    {i : ι} (hi : i ∈ a.support) : w i < d := by
  have hle : Finsupp.single i 1 ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  obtain ⟨b, hb⟩ := exists_add_of_le hle
  have hn : b ≠ 0 := by
    intro he
    rw [he, add_zero] at hb
    exact mem_support_iff.mp ha (by rw [hb, mi f hf])
  have e := hd (mem_support_iff.mp ha)
  rw [hb, map_add, Finsupp.weight_single, one_smul] at e
  exact e ▸ lt_add_of_pos_right _ (weight_pos hw hn)

lemma Minimal.below (mi : Minimal I) (hw : ∀ i, 0 < w i) (hf : f ∈ I)
    (hd : IsWeightedHomogeneous w f d) : Below w d f := by
  intro i hi
  have hv : i ∈ f.vars := by
    by_contra hn
    exact hi (pderiv_eq_zero_of_notMem_vars hn)
  obtain ⟨a, ha, hi⟩ := (mem_vars_iff_mem_support _).mp hv
  exact mi.lighter hw hf hd ha hi

variable [Fintype ι] {Y : ι → MvPolynomial ι k}

/-- Polynomial derivation in coordinates. -/
def delta (Y : ι → S) : Module.End k S where
  toFun f := row 1 f Y
  map_add' a b := by simp [row, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [row, Finset.smul_sum]

lemma delta_mul (Y : ι → S) (a b : S) :
    delta Y (a * b) = a * delta Y b + b * delta Y a := row_mul Y a b

lemma delta_C (Y : ι → S) (c : k) : delta Y (C c) = 0 := by
  change row 1 _ _ = _
  simp [row]

lemma delta_degree (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i))
    (hf : IsWeightedHomogeneous w f d) (n : ℕ) :
    IsWeightedHomogeneous w ((delta Y ^ n) f) d := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hV : ∀ i, IsWeightedHomogeneous w (Y i) ((1 : ℕ) * w i - (0 : ℤ)) := by simpa
    change IsWeightedHomogeneous w (row 1 _ Y) d
    simpa using row_degree ih hV

def Killed (Y : ι → S) (f : S) : Prop := ∃ n : ℕ, (delta Y ^ n) f = 0

namespace Killed
variable {a b : MvPolynomial ι k}

lemma back (h : Killed Y (delta Y a)) : Killed Y a := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, by rwa [pow_succ, mul_apply_eq_comp]⟩

lemma add (ha : Killed Y a) (hb : Killed Y b) : Killed Y (a + b) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨n + m, ?_⟩
  rw [map_add, pow_add, mul_apply_eq_comp _ _ b, hm, map_zero, add_zero,
    ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hn, map_zero]

lemma mul_aux (m n : ℕ) (ha : (delta Y ^ m) a = 0) (hb : (delta Y ^ n) b = 0) :
    Killed Y (a * b) := by
  induction m generalizing a n b with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at ha
    exact ⟨0, by simp [ha]⟩
  | succ m ih =>
    induction n generalizing b with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hb
      exact ⟨0, by simp [hb]⟩
    | succ n ih' =>
      apply back
      rw [delta_mul, mul_comm b]
      apply add
      · exact ih' (by rwa [pow_succ, mul_apply_eq_comp] at hb)
      · exact ih (n + 1) (by rwa [pow_succ, mul_apply_eq_comp] at ha) hb

lemma mul (ha : Killed Y a) (hb : Killed Y b) : Killed Y (a * b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact mul_aux m n hm hn

lemma of_support (h : ∀ m ∈ f.support, ∀ i ∈ m.support, Killed Y (X i)) : Killed Y f := by
  rw [as_sum f]
  refine Finset.sum_induction _ (Killed Y) (fun _ _ => add) ⟨0, by simp⟩ ?_
  intro m hm
  rw [monomial_eq]
  apply mul ⟨1, by rw [pow_one, delta_C]⟩
  have h1 : Killed Y 1 := ⟨1, by rw [pow_one, ← C_1, delta_C]⟩
  refine Finset.prod_induction (fun i => (X i : S) ^ m i) (Killed Y)
    (fun _ _ => mul) h1 ?_
  intro i hi
  have hx := h m hm i hi
  induction m i with
  | zero => simpa
  | succ n ih => rw [pow_succ]; exact ih.mul hx

end Killed

variable {D : Derivation k (MvPolynomial ι k ⧸ I) (MvPolynomial ι k ⧸ I)}

lemma Lifts.iterate (lift : Lifts D Y) (n : ℕ) (f : S) :
    Ideal.Quotient.mk I ((delta Y ^ n) f) = (D.toLinearMap ^ n) (Ideal.Quotient.mk I f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (lift.chain _).trans (congrArg D ih)

/-- Local nilpotence upstairs from nilpotence on a minimal quotient. -/
theorem Lifts.locally_nilpotent (lift : Lifts D Y) (nil : IsNilpotent D.toLinearMap)
    (mi : Minimal I) (hw : ∀ i, 0 < w i)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i)) (f : S) : Killed Y f := by
  obtain ⟨n, hn⟩ := nil
  have all (r : ℕ) : ∀ i, (w i).toNat = r → Killed Y (X i) := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro i hi
      have hin : (delta Y ^ n) (X i) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, lift.iterate, hn]
        rfl
      have hd := delta_degree hy (isWeightedHomogeneous_X k w i) n
      have hkill : Killed Y ((delta Y ^ n) (X i)) := by
        apply Killed.of_support
        intro a ha j hj
        have hlt := mi.lighter hw hin hd ha hj
        exact ih _ (hi ▸ (Int.toNat_lt_toNat (hw i)).mpr hlt) j rfl
      obtain ⟨m, hm⟩ := hkill
      exact ⟨m + n, by rwa [pow_add, mul_apply_eq_comp]⟩
  exact Killed.of_support fun _ _ i _ => all _ i rfl

end Monodromy
