module

public import ArbitraryMonodromy.PureBalanced
public import ArbitraryMonodromy.CompleteIntersection

@[expose] public section

/-! The pure-model criterion from positive Euler characteristic, without assuming regularity. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

/-- Polynomial generators in even degrees wᵢ and odd generators of
cohomological degree f.2 − 1. Their Koszul differential is f.1. -/
structure Weights (w : ι → ℤ) (F : Seq) : Prop where
  positive : ∀ i, 0 < w i
  even : ∀ i, Even (w i)
  homogeneous : Homogeneous w F
  degrees : ∀ f ∈ F, 0 < f.2
  parity : ∀ f ∈ F, Even f.2

def euler (β : ℤ → ℕ) : ℤ := ∑ᶠ n, (-1:ℤ)^n.natAbs * β n

def pureNumbers (w : ι → ℤ) (F : Seq) (n : ℤ) : ℕ :=
  ∑ i ∈ Finset.range (F.length+1), betti w F i (n+i)

namespace Weights
variable [Fintype ι] (H : Weights w F)

include H

theorem length (finite : (Function.support (pureNumbers w F)).Finite)
    (pos : 0 < euler (pureNumbers w F)) : F.length = Fintype.card ι := by
  obtain ⟨hf,hp⟩ := χ_finite_positive finite pos (fun _ => rfl) (betti_odd H.even H.parity)
  exact χ_length H.positive H.homogeneous H.degrees hf hp

omit [Fintype ι] in
theorem proper : relations F ≠ ⊤ := by
  have he : ∀ f ∈ F.map Prod.snd, 0 < f := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact H.degrees y hy
  let c : S →+* k := constantCoeff
  have h : relations F ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (show x ∈ F.map Prod.fst from hx)
    apply RingHom.mem_ker.mpr
    change y.1.coeff 0 = 0
    by_contra hn
    have H₀ := H.homogeneous y hy hn
    rw [map_zero] at H₀
    exact (he _ (List.mem_map_of_mem hy)).ne H₀
  intro e
  have h1 := h (show (1:S) ∈ relations F by rw [e]; trivial)
  exact one_ne_zero ((map_one c).symm.trans (RingHom.mem_ker.mp h1))

theorem regular (full : Full F) (size : F.length = Fintype.card ι) :
    RingTheory.Sequence.IsRegular S (F.map Prod.fst) := by
  refine ⟨(balanced_regular H.positive H.homogeneous H.degrees full size).weak,?_⟩
  change (⊤ : Ideal S) ≠ relations F * ⊤
  rw [Ideal.mul_top]
  exact Ne.symm H.proper

theorem numbers (full : Full F) (size : F.length = Fintype.card ι) (n : ℤ) :
    pureNumbers w F n = Hilbert.dim w (relations F) n := by
  unfold pureNumbers
  rw [at_zero_only _ _ (by
    intro i hi
    exact vanish H.homogeneous full size i _ (by omega))]
  simp only [Nat.cast_zero,add_zero]
  exact betti_zero H.positive H.homogeneous n

theorem le_numbers (n : ℤ) :
    Hilbert.dim w (relations F) n ≤ pureNumbers w F n := by
  have h := Finset.single_le_sum (f := fun i : ℕ => betti w F i (n+i))
    (fun _ _ => Nat.zero_le _) (show 0 ∈ Finset.range (F.length+1) by simp)
  rw [Nat.cast_zero,add_zero,betti_zero H.positive H.homogeneous] at h
  exact h

end Weights


end Monodromy.Pure
