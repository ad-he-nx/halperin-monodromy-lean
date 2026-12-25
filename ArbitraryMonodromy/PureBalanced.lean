module

public import ArbitraryMonodromy.PureDepth
public import ArbitraryMonodromy.PowerPresentation
public import ArbitraryMonodromy.SingularPureBetti
public import ArbitraryMonodromy.DescendPureOdd
public import ArbitraryMonodromy.FilteredEulerSeries

@[expose] public section

/-! A finite pure model with equal numbers of generators has only polynomial cohomology. The defining list is regular. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

lemma odd_part (even : ∀ i, Even (w i)) (he : ∀ f ∈ F, Even f.2)
    (hn : Odd n) : part w F i n = ⊥ := by
  induction F generalizing i n with
  | nil =>
    by_cases h : i = 0
    · erw [part,ite_eq_left h]
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      change IsWeightedHomogeneous w x n at hx
      change (show S from x) = 0
      apply MvPolynomial.ext
      intro m
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra ne
      exact (Int.not_even_iff_odd.mpr hn)
        ((hx ne) ▸ even_weight even m)
    · erw [part,ite_eq_right h]
  | cons f F ih =>
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := part_pair.mp h
    have H : ∀ a ∈ F, Even a.2 := fun a ha => he a (by simp [ha])
    rw [ih H hn] at hx
    rw [ih H (hn.sub_even (he f (by simp)))] at hy
    exact Prod.ext hx hy

lemma betti_odd (even : ∀ i, Even (w i)) (he : ∀ f ∈ F, Even f.2)
    (i n : ℤ) (hn : Odd n) : betti w F i n = 0 := by
  rw [betti,cycles,odd_part even he hn,bot_inf_eq,finrank_bot,Nat.zero_sub]

abbrev Full (F : Seq) : Prop :=
  ∃ e : ι → ℕ, ∀ i, X i ^ e i ∈ Ideal.ofList (F.map Prod.fst)

variable [Fintype ι]

theorem vanish (hf : Homogeneous w F) (finite : Full F)
    (size : F.length = Fintype.card ι) (i n : ℤ) (hi : 0 < i) :
    betti w F i n = 0 := by
  classical
  obtain ⟨e,he⟩ := finite
  let l := (Finset.univ : Finset ι).toList
  have H := Powers.regular k e (Finset.nodup_toList (Finset.univ : Finset ι))
  have mem : ∀ g ∈ Powers.equations k e l, g ∈ Ideal.ofList (F.map Prod.fst) := by
    intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact he j
  have lt : (F.length : ℤ) < i + (Powers.equations k e l).length := by
    simp [Powers.equations,l,size,hi]
  rw [betti,incoming,acyclic H mem lt hf,Nat.sub_self]

lemma at_zero_only {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ)
    (h : ∀ i : ℕ, 0 < i → f i = 0) : ∑ i ∈ Finset.range (N+1), f i = f 0 :=
  Finset.sum_eq_single_of_mem 0 (by simp) fun i _ ne => h i (Nat.pos_of_ne_zero ne)

theorem euler_quotient (hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    (finite : Full F) (size : F.length = Fintype.card ι) :
    χ w F = Hilbert.series w (Ideal.ofList (F.map Prod.fst)) := by
  funext n
  unfold χ alternating
  rw [at_zero_only _ _ (by
    intro i hi
    dsimp only
    rw [vanish hf finite size (↑i) n (by omega),Nat.cast_zero,mul_zero])]
  simp [betti_zero hw hf, Hilbert.series]

theorem balanced_regular (hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    (pos : ∀ f ∈ F, 0 < f.2) (finite : Full F) (size : F.length = Fintype.card ι) :
    RegularTail ⊥ (F.map Prod.fst) :=
  Hilbert.regular_of_euler hw F (fun a ha => ⟨pos a ha,hf a ha⟩)
    ((euler_quotient hw hf finite size).symm.trans (χ_eq hw hf))


end Monodromy.Pure
