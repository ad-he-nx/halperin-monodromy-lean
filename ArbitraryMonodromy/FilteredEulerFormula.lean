module

public import ArbitraryMonodromy.FilteredPerturbEuler
public import ArbitraryMonodromy.SullivanStructure
public import ArbitraryMonodromy.DescendContractible
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

@[expose] public section

/-! The exact Euler formula with no a priori sign hypothesis.
The number of odd generators is at least the number of even ones. -/

namespace Monodromy.Hilbert

theorem total_steps {ws es : List ℤ} {f g : ℤ → ℤ}
    (hw : ∀ i ∈ ws, 0 < i) (he : ∀ i ∈ es, 0 < i)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (pg : 0 < ∑ᶠ i, g i) (eq : steps ws f = steps es g) :
    ws.length ≤ es.length ∧ ws.prod * (∑ᶠ i, f i) =
      if ws.length = es.length then es.prod * (∑ᶠ i, g i) else 0 := by
  induction ws generalizing es f g with
  | nil =>
    cases es with
    | nil =>
      change f = g at eq
      simp [eq]
    | cons b es =>
      change f = _ at eq
      simp [eq,total_nonempty_steps hg]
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
      have h₀ : 0 < ∑ᶠ i, window b.toNat g i := by
        rw [total_window hg,Int.toNat_of_nonneg hb.le]
        exact mul_pos hb pg
      obtain ⟨le,h⟩ := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
        (fun i hi => he i (List.mem_cons_of_mem _ hi))
        (finite_window hf a.toNat) (finite_window hg b.toNat) h₀ H
      rw [total_window hf,Int.toNat_of_nonneg ha.le,total_window hg,
        Int.toNat_of_nonneg hb.le] at h
      simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ_inj,List.prod_cons]
      rw [mul_comm a,mul_comm b,mul_assoc,mul_assoc es.prod b]
      exact ⟨le,h⟩

lemma total_euler {ws es : List ℤ} {f : ℤ → ℤ}
    (hw : ∀ i ∈ ws, 0 < i) (he : ∀ i ∈ es, 0 < i)
    (hf : (Function.support f).Finite) (eq : steps ws f = steps es delta) :
    ws.length ≤ es.length ∧ ws.prod * (∑ᶠ i, f i) =
      if ws.length = es.length then es.prod else 0 := by
  have hz (i) (hi : i ≠ 0) : delta i = 0 := ite_eq_right hi
  have hg : (Function.support delta).Finite :=
    (Set.finite_singleton 0).subset (fun i hi => by
      exact Set.mem_singleton_iff.mpr (by_contra fun hn => hi (hz i hn)))
  have ht : (∑ᶠ i, delta i) = 1 := by rw [finsum_eq_single delta 0 hz]; simp [delta]
  simpa only [ht,mul_one] using total_steps hw he hf hg (by rw [ht]; decide) eq

end Monodromy.Hilbert

namespace Monodromy.Pure
open MvPolynomial
universe u v
variable {ι : Type v} {k : Type u} [Field k]
variable {F : List (MvPolynomial ι k × ℤ)} {w : ι → ℤ} [Fintype ι]

theorem χ_formula (hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    (he : ∀ f ∈ F, 0 < f.2) (finite : (Function.support (χ w F)).Finite) :
    Fintype.card ι ≤ F.length ∧ (∏ i, w i) * (∑ᶠ n, χ w F n) =
      if Fintype.card ι = F.length then (F.map Prod.snd).prod else 0 := by
  classical
  let xs := (Finset.univ : Finset ι).toList
  have eq : Hilbert.steps (xs.map w) (χ w F) =
      Hilbert.steps (F.map Prod.snd) Hilbert.delta := by
    rw [χ_eq hw hf,Hilbert.commute,Hilbert.variables_series k hw xs
      (Finset.nodup_toList _) (by simp [xs])]
  have hx : ∀ i ∈ xs.map w, 0 < i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact hw j
  have hy : ∀ i ∈ F.map Prod.snd, 0 < i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact he j hj
  simpa [xs,Finset.prod_map_toList] using Hilbert.total_euler hx hy finite eq

theorem Perturbation.euler_formula (P : Perturbation w F) (H : Weights w F)
    (finite : ∀ i, (Function.support (betti w F i)).Finite) :
    Fintype.card ι ≤ F.length ∧ (∏ i, w i) * Pure.euler P.β =
      if Fintype.card ι = F.length then (F.map Prod.snd).prod else 0 := by
  obtain ⟨hf,he⟩ := alternating_total (b := betti w F) (N := F.length)
    (pureBetti_finite finite) (fun _ => rfl) (betti_odd H.even H.parity)
  rw [Pure.euler,← (P.euler H.positive H.homogeneous finite).2,← he]
  exact χ_formula H.positive H.homogeneous H.degrees hf

end Monodromy.Pure

namespace Monodromy.Sullivan.Data
open Monodromy.Pure
universe u v
variable {k : Type u} [Field k] {Y : Type v} [TopologicalSpace Y] (M : Data k Y)
local instance : Fintype M.vars := M.fintype

/-- Count the generators and evaluate the topological Euler
characteristic by integer arithmetic on their degrees. -/
theorem euler_formula (finite : (Function.support (numbers k Y)).Finite) :
    Fintype.card M.vars ≤ M.equations.length ∧
    (∏ i, M.weights i) * euler (numbers k Y) =
      if Fintype.card M.vars = M.equations.length then
        (M.equations.map Prod.snd).prod else 0 := by
  have := finite_of_full (M.finite_quotient finite)
  rw [M.comparison.numbers_eq M.degrees]
  exact M.model.euler_formula M.degrees
    (betti_support M.degrees.positive M.degrees.homogeneous)

lemma weights_pos : 0 < ∏ i, M.weights i :=
  Finset.prod_pos fun i _ => M.degrees.positive i

lemma degrees_pos : 0 < (M.equations.map Prod.snd).prod := by
  apply List.prod_pos
  intro i hi
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
  exact M.degrees.degrees f hf

theorem positive_iff_balanced (finite : (Function.support (numbers k Y)).Finite) :
    0 < euler (numbers k Y) ↔ M.equations.length = Fintype.card M.vars := by
  constructor
  · exact M.comparison.size M.degrees (M.finite_quotient finite)
  · intro h
    have H := (M.euler_formula finite).2
    rw [ite_eq_left h.symm] at H
    exact pos_of_mul_pos_right (H.symm ▸ M.degrees_pos) M.weights_pos.le

theorem vanishes_iff_unbalanced (finite : (Function.support (numbers k Y)).Finite) :
    euler (numbers k Y) = 0 ↔ Fintype.card M.vars < M.equations.length := by
  obtain ⟨le,H⟩ := M.euler_formula finite
  constructor
  · intro hz
    exact lt_of_le_of_ne le fun h =>
      ((M.positive_iff_balanced finite).mpr h.symm).ne' hz
  · intro h
    rw [ite_eq_right h.ne] at H
    exact (mul_eq_zero.mp H).resolve_left M.weights_pos.ne'

include M in
theorem euler_nonneg (finite : (Function.support (numbers k Y)).Finite) :
    0 ≤ euler (numbers k Y) := by
  rcases (M.euler_formula finite).1.eq_or_lt with h|h
  · exact ((M.positive_iff_balanced finite).mpr h.symm).le
  · exact ((M.vanishes_iff_unbalanced finite).mpr h).ge

open Singular Singular.Fib Module

include M in
theorem even_of_positive (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) (n : ℕ) (ho : Odd n) :
    Subsingleton (H k Y n) := by
  let L := M.comparison.linear M.degrees (M.finite_quotient finite)
    ((M.positive_iff_balanced finite).mp pos) n
  have he := piece_odd M.degrees.even (relations M.equations) (n : ℤ)
    (by exact_mod_cast ho)
  have hz (x : H k Y n) : (L x).val = 0 := by
    exact (Submodule.eq_bot_iff _).mp he _ (L x).property
  exact ⟨fun x y => L.injective (Subtype.ext ((hz x).trans (hz y).symm))⟩

theorem euler_even (h : ∀ n : ℕ, Odd n → Subsingleton (H k Y n)) :
    euler (numbers k Y) = ∑ᶠ n, (numbers k Y n : ℤ) := by
  unfold euler
  apply congrArg finsum
  funext n
  cases n with
  | negSucc n => exact mul_zero _
  | ofNat n =>
    change (-1:ℤ)^n * (finrank k (H k Y n) : ℤ) = _
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_one_pow,one_mul]; rfl
    · have := h n ho
      change _ = (finrank k (H k Y n) : ℤ)
      rw [finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]

include M in
theorem positive_iff_even [Nonempty Y] (finite : (Function.support (numbers k Y)).Finite) :
    0 < euler (numbers k Y) ↔ ∀ n : ℕ, Odd n → Subsingleton (H k Y n) := by
  refine ⟨M.even_of_positive finite,fun h => ?_⟩
  rw [euler_even h]
  refine finsum_pos (fun _ => by exact_mod_cast Nat.zero_le _) ⟨0,?_⟩ ?_
  · have := Perturbation.columns_finite M.degrees.positive M.equations 0
    have : FiniteDimensional k (H k Y 0) := (M.comparison.iso 0).symm.finiteDimensional
    have : Nontrivial (H k Y 0) :=
      (Contractible.one_injective (k := k) (Classical.arbitrary Y)).nontrivial
    change 0 < (finrank k (H k Y 0) : ℤ)
    exact_mod_cast Module.finrank_pos
  · exact finite.subset (fun n hn he => hn (by simp [he]))

/-- The expected cohomological dimension calculated from the degrees
of the polynomial generators and their equations. -/
noncomputable def formalDimension : ℤ :=
  (M.equations.map Prod.snd).sum - ∑ i, M.weights i

theorem numbers_series (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) :
    (fun n => (numbers k Y n : ℤ)) = Hilbert.steps (M.equations.map Prod.snd)
      (Hilbert.series M.weights (⊥ : Ideal (MvPolynomial M.vars k))) := by
  let H := M.degrees
  have full := M.finite_quotient finite
  have size := (M.positive_iff_balanced finite).mp pos
  rw [← χ_eq H.positive H.homogeneous,euler_quotient H.positive H.homogeneous full size,
    M.comparison.numbers_eq M.degrees]
  funext n
  exact congrArg Nat.cast (M.model.β_eq H.positive H.homogeneous
    (vanish H.homogeneous full size) n)

include M in
theorem connected (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) : numbers k Y 0 = 1 := by
  have e := congrFun (M.numbers_series finite pos) 0
  have he : ∀ i ∈ M.equations.map Prod.snd, 0 < i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact M.degrees.degrees j hj
  rw [Hilbert.steps_zero (Hilbert.below M.degrees.positive _) he,
    Hilbert.at_zero k M.degrees.positive] at e
  exact Nat.cast_eq_one.mp e

theorem symmetry (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) (n : ℤ) :
    numbers k Y n = numbers k Y (M.formalDimension - n) := by
  let ws := (Finset.univ.toList.map M.weights)
  let es := M.equations.map Prod.snd
  let f := fun n => (numbers k Y n : ℤ)
  have he : Hilbert.steps ws f = Hilbert.steps es Hilbert.delta := by
    dsimp [f,ws,es]
    rw [M.numbers_series finite pos,Hilbert.commute,
      Hilbert.variables_series k M.degrees.positive _ (Finset.nodup_toList _) (by simp)]
  have hw : ∀ i ∈ ws, 0 < i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact M.degrees.positive j
  have hl : es.length = ws.length := by
    simp [es,ws,(M.positive_iff_balanced finite).mp pos]
  have hn : ∀ i < 0, f i = 0 := by
    intro i hi
    cases i with
    | ofNat n => exact (hi.not_ge (Int.natCast_nonneg n)).elim
    | negSucc _ => exact Nat.cast_zero
  obtain ⟨b,hb⟩ := finite.bddAbove
  have hg (i : ℤ) (hi : b < i) : f i = 0 := by
    have hz : numbers k Y i = 0 := Function.notMem_support.mp (fun h => hi.not_ge (hb h))
    simp [f,hz]
  have H := Hilbert.symmetry hl hw hn ⟨b,hg⟩ he n
  rw [formalDimension,← Finset.sum_map_toList]
  exact Nat.cast_inj (R := ℤ) |>.mp H

/-- The last Betti number is one and all higher ones are zero. -/
theorem top (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) :
    numbers k Y M.formalDimension = 1 ∧ ∀ n > M.formalDimension, numbers k Y n = 0 := by
  constructor
  · rw [M.symmetry finite pos,sub_self,M.connected finite pos]
  · intro n hn
    rw [M.symmetry finite pos]
    have h : M.formalDimension - n < 0 := by omega
    generalize M.formalDimension - n = i at h ⊢
    cases i with
    | ofNat m => exact (h.not_ge (Int.natCast_nonneg m)).elim
    | negSucc _ => rfl

end Monodromy.Sullivan.Data
