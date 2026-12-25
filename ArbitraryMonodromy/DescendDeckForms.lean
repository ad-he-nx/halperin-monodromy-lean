module

public import ArbitraryMonodromy.DescendDeckQuot
public import ArbitraryMonodromy.FilteredDeck
public import ArbitraryMonodromy.FilteredDeckStandard

@[expose] public section

/-! The projection to the universal cover of the singular simplicial
set, in the commutative model. In particular that model is connected
and has vanishing first cohomology. -/

noncomputable section
namespace Monodromy.PL.Deck
open Singular
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X}

lemma unit_ne (b : X) : (forms b).unit ≠ 0 :=
  (shape b).unit_ne (ContinuousMap.const _ b,1)

lemma rational_unit (b : X) : (rationalForms X).unit ≠ 0 := by
  intro h
  have he := (forget b).map_unit
  rw [h,map_zero] at he
  exact unit_ne b he.symm

lemma forget_zero_inj (b : X) : Function.Injective ((forget b).mapH 0) := by
  intro x y he
  apply (rational X 0).injective
  apply Singular.Deck.zero_inj b
  rw [←forget_equiv,←forget_equiv,he]

lemma forget_one (b : X) (x : (rationalForms X).H 1) : (forget b).mapH 1 x = 0 := by
  apply (equiv b 1).injective
  rw [forget_equiv,Singular.Deck.pull_one,map_zero]

variable (hm : Singular.Deck.Mobile b) [FiniteDimensional ℚ (Singular.H ℚ X 1)]
include hm

theorem forget_onto (n : ℕ) : Function.Surjective ((forget b).mapH n) := by
  intro x
  obtain ⟨y,hy⟩ := Singular.Deck.onto hm n (equiv b n x)
  obtain ⟨z,rfl⟩ := (rational X n).surjective y
  exact ⟨z,(equiv b n).injective ((forget_equiv b n z).trans hy)⟩

theorem forget_kernel (n : ℕ) (x : (rationalForms X).H (n+1)) :
    (forget b).mapH (n+1) x = 0 ↔ rational X (n+1) x ∈ Singular.Deck.products X n := by
  rw [←(equiv b (n+1)).map_eq_zero_iff,forget_equiv,←Singular.Deck.kernel hm,LinearMap.mem_ker]

theorem connected : (forms b).SimplyConnected where
  unit_ne := unit_ne b
  first :=
    have := Singular.Deck.vanish_one hm
    (equiv b 1).injective.subsingleton
  constants z := by
    let u : (forms b).Z 0 := ⟨(forms b).unit,(forms b).closed⟩
    let e := (LinearEquiv.ofBijective ((forget b).mapH 0)
      ⟨forget_zero_inj b,forget_onto hm 0⟩).symm.trans (rational X 0)
    let g := e.toLinearMap.comp ((forms b).toH 0)
    have hi : Function.Injective g := e.injective.comp (forms b).zero_injective
    obtain ⟨a,ha⟩ := Fib.degree_zero (g z)
    obtain ⟨r,hr⟩ := Fib.degree_zero (g u)
    have hn : r ≠ 0 := by
      intro he
      rw [he,zero_smul] at hr
      exact unit_ne b (congrArg Subtype.val (hi (hr.symm.trans (map_zero _).symm)))
    refine ⟨a/r,?_⟩
    have H : z = (a/r) • u := hi (by rw [map_smul,←ha,←hr,smul_smul,div_mul_cancel₀ _ hn])
    exact congrArg Subtype.val H

theorem finite (n : ℕ) [FiniteDimensional ℚ (Singular.H ℚ X n)] :
    FiniteDimensional ℚ ((forms b).H n) :=
  have := Singular.Deck.finite hm n
  (equiv b n).symm.finiteDimensional

end Monodromy.PL.Deck
