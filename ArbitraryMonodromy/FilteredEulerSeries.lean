module

public import ArbitraryMonodromy.FilteredEulerSum
public import ArbitraryMonodromy.FilteredEulerRegular
public import ArbitraryMonodromy.PureRank

@[expose] public section

/-! The Euler series of the pure complex is a product of differences.
Positive finite Euler characteristic forces equal numbers of even and
odd generators, without assuming that the equations are regular. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

def χ (w : ι → ℤ) (F : Seq) (n : ℤ) : ℤ :=
  alternating F.length (fun i => betti w F i n)

theorem χ_finite_positive {β : ℤ → ℕ} (finite : (Function.support β).Finite)
    (positive : 0 < ∑ᶠ d, (-1:ℤ)^d.natAbs * β d)
    (diag : ∀ d, β d = ∑ i ∈ Finset.range (F.length+1), betti w F i (d+i))
    (even : ∀ i n, Odd n → betti w F i n = 0) :
    (Function.support (χ w F)).Finite ∧ 0 < ∑ᶠ n, χ w F n := by
  obtain ⟨hf,he⟩ := alternating_total (b := betti w F) finite diag even
  exact ⟨hf,he.symm ▸ positive⟩

variable [Fintype ι]

theorem rank_steps (hw : ∀ i, 0 < w i) (F : Seq) (n : ℤ) :
    alternating F.length (fun i => rank w F i n) =
      Hilbert.steps (F.map Prod.snd) (Hilbert.series w (⊥ : Ideal S)) n := by
  induction F generalizing n with
  | nil =>
    rw [List.length_nil,alternating_empty,rank_nil k hw,ite_eq_left rfl]
    rfl
  | cons f F ih =>
    rw [List.length_cons,List.map_cons,Hilbert.steps,Hilbert.steps_diff,Hilbert.diff]
    refine (alternating_cons F.length
      (r := fun i => rank w (f::F) i n) (b := fun i => rank w F i n)
      (a := fun i => rank w F i (n-f.2)) (fun i => rank_cons hw f F i n)
      (rank_outside (.inl (by decide))) (rank_outside (.inr (by omega)))).trans ?_
    rw [ih,ih]

theorem χ_eq (hw : ∀ i, 0 < w i) (hf : Homogeneous w F) :
    χ w F = Hilbert.steps (F.map Prod.snd) (Hilbert.series w (⊥ : Ideal S)) := by
  funext n
  exact (alternating_rank F.length
    (r := fun i => rank w F i n) (b := fun i => betti w F i n)
    (a := fun i => incoming w F i n) (fun i => rank_eq hw hf i n)
    (incoming_outside hf (.inl (by decide))) (rank_outside (.inr (by omega)))).trans
      (rank_steps hw F n)

theorem χ_length (hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    (he : ∀ f ∈ F, 0 < f.2) (finite : (Function.support (χ w F)).Finite)
    (positive : 0 < ∑ᶠ n, χ w F n) : F.length = Fintype.card ι := by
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
  simpa [xs] using Hilbert.length_eq_of_euler hx hy finite positive eq

end Monodromy.Pure
