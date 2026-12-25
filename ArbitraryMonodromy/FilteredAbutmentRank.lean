module

public import ArbitraryMonodromy.FilteredPageEuler
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public section

/-! Summing the associated graded dimensions on a diagonal recovers
the dimension of the abutment. We also obtain its finite-dimensionality
from page two. -/

noncomputable section
namespace Monodromy.Filtered.Abutment
open Module
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k} {r p n : ℤ}
    {T : ModuleCat.{v} k} (W : A.Abutment n T) (h : A.Bounded)

def diagonal (h : A.Bounded) (s : Stable r (p,n-p)) :
    A.E r (p,n-p) ≃ₗ[k] W.Gr p := by
  generalize he : n-p = q at s ⊢
  have hn : n = total (p,q) := by unfold total; simp only; omega
  subst n
  exact W.convergence h s

include h in
lemma finite_gr (fd : ∀ i, FiniteDimensional k (A.E 2 i)) (p : ℤ) :
    FiniteDimensional k (W.Gr p) := by
  let m := p.toNat + (n-p).toNat
  have he : Stable (m+2) (p,n-p) := by unfold Stable m; simp only;omega
  have fin (j : ℕ) : FiniteDimensional k (A.E (j+2) (p,n-p)) := by
    induction j with
    | zero => exact fd _
    | succ j ih =>
      rw [show (↑(j+1)+2:ℤ) = j+2+1 by omega]
      exact A.finite_next _ _
  have := fin m
  exact (W.diagonal h he).finiteDimensional

abbrev lower (p : ℤ) : Submodule k (W.level p) := (W.level (p+1)).comap (W.level p).subtype

def lowerEquiv (p : ℤ) : W.lower p ≃ₗ[k] W.level (p+1) :=
  (Submodule.equivMapOfInjective _ (W.level p).subtype_injective (W.lower p)).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]
      exact W.antitone (by omega))))

include W h in
lemma finite (fd : ∀ i, FiniteDimensional k (A.E 2 i)) : FiniteDimensional k T := by
  have step (m : ℕ) (p : ℤ) (hp : n < p+m) : FiniteDimensional k (W.level p) := by
    induction m generalizing p with
    | zero => rw [W.bounded h (by omega)]; infer_instance
    | succ m ih =>
      have := ih (p+1) (by omega)
      have := (W.lowerEquiv p).symm.finiteDimensional
      have := W.finite_gr h fd p
      exact Module.Finite.of_submodule_quotient (W.lower p)
  have he := step (n.toNat+1) 0 (by omega)
  rw [W.exhaustive] at he
  exact (Submodule.topEquiv : (⊤ : Submodule k T) ≃ₗ[k] T).finiteDimensional

variable [FiniteDimensional k T]

lemma level_rank (p : ℤ) :
    finrank k (W.Gr p) + finrank k (W.level (p+1)) = finrank k (W.level p) := by
  rw [← (W.lowerEquiv p).finrank_eq]
  exact (W.lower p).finrank_quotient_add_finrank

lemma sum_level (m : ℕ) :
    (∑ p ∈ Finset.range m, finrank k (W.Gr p)) + finrank k (W.level m) = finrank k T := by
  induction m with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,Nat.cast_zero,W.exhaustive,finrank_top]
  | succ m ih =>
    rw [Finset.sum_range_succ,add_assoc,Nat.cast_succ,W.level_rank]
    exact ih

include h in
lemma rank_outside (p : ℤ) (hp : p < 0 ∨ n < p) : finrank k (W.Gr p) = 0 := by
  have he := W.level_rank p
  rcases hp with hp|hp
  · have hm (r : ℤ) (hr : r ≤ 0) : W.level r = W.level 0 := by
      unfold level
      rw [h.full hr]
    have hh : finrank k (W.level p) = finrank k (W.level (p+1)) := by
      rw [hm p hp.le,hm (p+1) (by omega)]
    omega
  · have hh : finrank k (W.level p) = 0 := by rw [W.bounded h hp,finrank_bot]
    omega

include h in
lemma sum_gr :
    (∑ᶠ p, (finrank k (W.Gr p) : ℤ)) = (finrank k T : ℤ) := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  let m := n.toNat+1
  have hs : Function.support (fun p => (finrank k (W.Gr p) : ℤ)) ⊆
      (↑((Finset.range m).map f) : Set ℤ) := by
    intro p hp
    have hl : ¬ (p < 0 ∨ n < p) := fun hz => hp (by dsimp only; rw [W.rank_outside h p hz,Nat.cast_zero])
    exact Finset.mem_map.mpr ⟨p.toNat,Finset.mem_range.mpr (by unfold m;omega),by
      change (p.toNat:ℤ) = p
      omega⟩
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_map,← Nat.cast_sum]
  have he := W.sum_level m
  rw [W.bounded h (by unfold m;omega),finrank_bot,add_zero] at he
  exact congrArg Nat.cast he

end Monodromy.Filtered.Abutment
