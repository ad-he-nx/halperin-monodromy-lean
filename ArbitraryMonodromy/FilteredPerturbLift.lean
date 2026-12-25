module

public import ArbitraryMonodromy.FilteredPerturbation

@[expose] public section

/-! A triangular primitive construction. For a closed element whose
polynomial class vanishes, successive corrections kill each component
starting at exterior degree zero. All corrections have zero polynomial
component. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

namespace Perturbation
variable (P : Perturbation w F) {m : ℤ}

variable [Fintype ι] (hw : ∀ j, 0 < w j) (hf : Homogeneous w F)
    (acyclic : ∀ i n, 0 < i → betti w F i n = 0)

include hw hf acyclic

lemma cycles_eq_boundaries (hi : 0 < i) (n : ℤ) :
    cycles w F i n = boundaries w F i n := by
  have := finite_part hw F i n
  have : FiniteDimensional k (cycles w F i n) :=
    Submodule.finiteDimensional_of_le (show cycles w F i n ≤ part w F i n from inf_le_left)
  have he := acyclic i n hi
  unfold betti incoming at he
  exact (Submodule.eq_of_le_of_finrank_le (boundaries_le hf) (Nat.sub_eq_zero_iff_le.mp he)).symm

lemma component_boundary (x : columns w F n) (hx : P.D n x = 0)
    (hq : quotientMap w F n x = 0) (i : ℕ) (hz : ∀ j < i, x j = 0) :
    (x i).val ∈ boundaries w F i (n+i) := by
  cases i with
  | zero =>
    have he := (quotient_exact hf x).mp hq
    simpa using he
  | succ i =>
    rw [← cycles_eq_boundaries hw hf acyclic (by omega : (0 : ℤ) < ↑(i+1))]
    refine ⟨(x (i+1)).property,?_⟩
    change d F (x (i+1)).val = 0
    rw [← P.leading n i x (fun j h => hz j (by omega)),hx]
    rfl

lemma correct (e : m+1=n) (x : columns w F n) (hx : P.D n x = 0)
    (hq : quotientMap w F n x = 0) (i : ℕ) (hz : ∀ j < i, x j = 0) :
    ∃ y : columns w F m, y 0 = 0 ∧ ∀ j < i+1, (x-P.δ e y) j = 0 := by
  obtain ⟨a,ha,he⟩ := P.component_boundary hw hf acyclic x hx hq i hz
  have hm : a ∈ part w F ↑(i+1) (m+↑(i+1)) := by
    rw [Nat.cast_succ,show m+(i+1) = n+i by omega]
    exact ha
  let y : columns w F m :=
    Pi.single (M := fun j : ℕ => part w F j (m+j)) (i+1) ⟨a,hm⟩
  have hy : ∀ j ≤ i, y j = 0 := fun j hj => Pi.single_eq_of_ne (by omega) _
  refine ⟨y,hy 0 (Nat.zero_le _),?_⟩
  intro j hj
  rw [Pi.sub_apply,sub_eq_zero]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact (hz j lt).trans (P.δ_of_zero e i y hy j lt).symm
  · apply Subtype.ext
    rw [P.δ_leading e j y (fun l h => hy l h.le),show y (j+1) = _ from Pi.single_eq_same _ _]
    exact he.symm

theorem primitive (e : m+1=n) (x : columns w F n) (hx : P.D n x = 0)
    (hq : quotientMap w F n x = 0) :
    ∃ y : columns w F m, y 0 = 0 ∧ P.δ e y = x := by
  have H (i : ℕ) : ∃ y : columns w F m, y 0 = 0 ∧ ∀ j < i, (x-P.δ e y) j = 0 := by
    induction i with
    | zero => exact ⟨0,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨y,hy,he⟩ := ih
      have hd : P.D n (x-P.δ e y) = 0 := by rw [map_sub,hx,P.δ_square,sub_zero]
      have hq' : quotientMap w F n (x-P.δ e y) = 0 := by
        rw [map_sub,hq,P.quotient_boundary,sub_zero]
      obtain ⟨z,hz,hc⟩ := P.correct hw hf acyclic e _ hd hq' i he
      refine ⟨y+z,by rw [Pi.add_apply,hy,hz,add_zero],?_⟩
      rw [map_add,← sub_sub]
      exact hc
  obtain ⟨y,hy,he⟩ := H (F.length+1)
  refine ⟨y,hy,(sub_eq_zero.mp ?_).symm⟩
  funext j
  rcases lt_or_ge j (F.length+1) with lt|le
  · exact he j lt
  · exact columns_top _ j le

theorem closed_lift (t : piece w (relations F) n) :
    ∃ x : columns w F n, P.D n x = 0 ∧ quotientMap w F n x = t.val := by
  obtain ⟨a,ha⟩ := quotient_surj t
  obtain ⟨y,hy,he⟩ := P.primitive hw hf acyclic (m := n) rfl (P.D n a) (P.square n a)
    (P.quotient_boundary (m := n) rfl a)
  refine ⟨a-y,?_,by rw [map_sub,ha,quotient_vanish hy,sub_zero]⟩
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr he.symm)

end Perturbation
end Monodromy.Pure
