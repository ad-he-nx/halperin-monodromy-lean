module

public import ArbitraryMonodromy.Logarithm
public import ArbitraryMonodromy.Defect
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-! §5. A prime-order symmetry gives a nilpotent derivation. We use parameter
reflection for the middle pairing, so no formal power series denominators occur. -/

namespace Monodromy
open Module
variable {k A G : Type*} [Field k] [CommRing A] [Algebra k A] [Group G]

namespace Interpolation
variable {g : End k A} {p : ℕ}

lemma pow_mem (V : Submodule k A) (stable : ∀ x ∈ V, g x ∈ V)
    {x : A} (hx : x ∈ V) (n : ℕ) : (g ^ n) x ∈ V := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact stable _ ih

lemma power_fixed {x : A} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, h]

lemma middle (p : ℕ) [CharP k p] (hp : 0 < p) (ord : g ^ p = 1)
    (mul : ∀ a b, g (a * b) = g a * g b) (V : Submodule k A)
    (stable : ∀ x ∈ V, g x ∈ V)
    (pair : ∀ x ∈ V, ∀ y ∈ V, g (x * y) = x * y)
    (nil : (g - 1) ^ p = 0)
    {x y : A} (hx : x ∈ V) (hy : y ∈ V) :
    logMap p g (x * y) = logMap p g x * y + x * logMap p g y := by
  have skew (i : ℕ) (hi : i < p) : (g ^ i) x * y = x * (g ^ (p - i)) y := by
    let z := (g ^ (p - i)) y
    have hz := pow_mem V stable hy (p - i)
    have hc : (g ^ i) z = y := by
      unfold z
      rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hi.le, ord, one_apply_eq_self]
    have he := congrFun (orbit_mul mul x z) i
    change (g ^ i) (x * z) = (g ^ i) x * (g ^ i) z at he
    rw [power_fixed (pair x hx z hz), hc] at he
    exact he.symm
  have skewD : logMap p g x * y = x * (-logMap p g y) := by
    have sy := slope_reflect p (k := k) (show p - 1 < p by omega)
      (orbit_path (nodes_prime p) le_rfl (by rw [nil]; rfl : ((g - 1) ^ p) y = 0))
    rw [log_apply, log_apply, ← sy]
    simp only [slope, orbit, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_mul_assoc, mul_smul_comm, skew i (Finset.mem_range.mp hi)]
  rw [log_fixed (nodes_prime p) hp (by rw [LinearMap.sub_apply, one_apply_eq_self,
    pair x hx y hy, sub_self]), skewD, mul_neg, neg_add_cancel]

lemma nil_on_subspace [FiniteDimensional k A] (nil : IsNilpotent (g - 1))
    (V : Submodule k A) (stable : ∀ x ∈ V, g x ∈ V) (x : A) (hx : x ∈ V) :
    ((g - 1) ^ finrank k V) x = 0 := by
  obtain ⟨n, hn⟩ := nil
  have h : ∀ y ∈ V, (g - 1) y ∈ V := fun y hy => V.sub_mem (stable y hy) hy
  let N : End k V := (g - 1).restrict h
  have he (i : ℕ) : ((N ^ i) ⟨x, hx⟩ : V).val = ((g - 1) ^ i) x := by
    unfold N
    rw [End.pow_restrict]
    rfl
  have hm : (⟨x, hx⟩ : V) ∈ LinearMap.ker (N ^ n) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [he, hn]
    rfl
  have hc := LinearMap.mem_ker.mp (End.ker_pow_le_ker_pow_finrank N n hm)
  rw [← he, hc]
  rfl

end Interpolation
open Interpolation

/-- The graded linear-algebra input from duality. Symmetry of the Hilbert function,
the one-dimensional top piece, and the degree of products suffice. -/
structure Duality (V : ℤ → Submodule k A) (m : ℤ) : Prop where
  span : ⨆ i, V i = ⊤
  separate : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  products : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j, x * y ∈ V (i + j)
  top : finrank k (V m) = 1
  symmetry : ∀ i, finrank k (V i) = finrank k (V (m - i))

namespace Duality
variable {V : ℤ → Submodule k A} {m : ℤ} (P : Duality V m)
    [FiniteDimensional k A]
include P

lemma sum_le {i j : ℤ} (h : i ≠ j) :
    finrank k (V i) + finrank k (V j) ≤ finrank k A := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (V i) (V j)
  rw [(P.separate _ _ h).eq_bot, finrank_bot, add_zero] at he
  rw [← he]
  exact Submodule.finrank_le _

omit [FiniteDimensional k A] in
lemma leibniz_of_homogeneous (D : End k A) (h : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j,
    D (x * y) = D x * y + x * D y) (x y : A) :
    D (x * y) = D x * y + x * D y := by
  have all (z : A) : z ∈ ⨆ i, V i := by rw [P.span]; trivial
  refine Submodule.iSup_induction V (all x) (motive := fun z =>
    D (z * y) = D z * y + z * D y) ?_ (by simp) ?_
  · intro i a ha
    refine Submodule.iSup_induction V (all y) (motive := fun z =>
      D (a * z) = D a * z + a * D z) (fun j b hb => h i j a ha b hb) (by simp) ?_
    intro b c hb hc
    rw [mul_add, map_add, hb, hc, map_add, mul_add, mul_add]
    ring
  · intro a b ha hb
    rw [add_mul, map_add, ha, hb, map_add, add_mul, add_mul]
    ring

theorem prime_derivation [Nontrivial A] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (dim : finrank k A < p) {g : End k A} (ord : g ^ p = 1) (hne : g ≠ 1)
    (mul : ∀ x y, g (x * y) = g x * g y)
    (stable : ∀ i, ∀ x ∈ V i, g x ∈ V i) :
    ∃ D : Derivation k A A, D ≠ 0 ∧ IsNilpotent D.toLinearMap ∧
      ∀ i, ∀ x ∈ V i, D x ∈ V i := by
  let : CharP (End k A) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k (End k A)) p hp.out.ne_zero
  have nil : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right _), ord, one_pow, sub_self]
  have kill := fun i => nil_on_subspace (g := g) ⟨p, nil⟩ (V i) (stable i)
  have fixed (z : A) (hz : z ∈ V m) : g z = z := by
    have he := kill m z hz
    rw [P.top, pow_one, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at he
    exact he
  have rule : ∀ x y, logMap p g (x * y) = logMap p g x * y + x * logMap p g y := by
    apply P.leibniz_of_homogeneous
    intro i j x hx y hy
    by_cases h : i = j ∧ i + j = m
    · obtain ⟨rfl, e⟩ := h
      apply middle p hp.out.pos ord mul (V i) (stable i) _ nil hx hy
      intro a ha b hb
      exact fixed _ (e ▸ P.products i i a ha b hb)
    · have hsum : finrank k (V i) + finrank k (V j) ≤ finrank k A := by
        by_cases ij : i = j
        · rw [P.symmetry i]
          exact P.sum_le (by omega)
        · exact P.sum_le ij
      exact log_leibniz (nodes_prime p) mul (by omega) (kill i x hx) (kill j y hy)
  have hD : ∀ x y, logMap p g (x * y) = x • logMap p g y + y • logMap p g x := by
    intro x y
    rw [rule, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨Derivation.mk' _ hD, ?_, log_nilpotent (nodes_prime p) hp.out.pos ⟨p, nil⟩,
    fun i _ hx => log_mem g p (V i) (stable i) hx⟩
  exact fun h => log_ne_zero (nodes_prime p) hp.out.one_lt ⟨p, nil⟩ hne
    (congrArg Derivation.toLinearMap h)

end Duality

/-- Use Cauchy's theorem to obtain the invertibility needed for averaging. -/
theorem order_unit [Finite G] [FiniteDimensional k A] [Nontrivial A]
    (p : ℕ) [CharP k p] [hp : Fact p.Prime] (dim : finrank k A < p)
    (P : GradedAction k G A) {m : ℤ} (duality : Duality P.grade m)
    (faithful : Function.Injective P.rep)
    (vanish : ∀ D : Derivation k A A, IsNilpotent D.toLinearMap →
      D.toLinearMap ∈ P.shifts 0 → D = 0) : (Nat.card G : k) ≠ 0 := by
  intro hc
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p ((CharP.cast_eq_zero_iff k p _).mp hc)
  have ord : P.rep g ^ p = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hne : P.rep g ≠ 1 := by
    intro h
    have eq := faithful (h.trans P.rep.map_one.symm)
    exact hp.out.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr eq))
  obtain ⟨D, ne, nil, hs⟩ :=
    duality.prime_derivation p dim ord hne (P.mul g) (P.stable g)
  exact ne (vanish D nil (fun i a ha => by rw [sub_zero]; exact hs i a ha))

end Monodromy
