module

public import ArbitraryMonodromy.EigenProducts
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-! Jordan–Chevalley for degree-zero derivations. The semisimple part
acts by the generalized eigenvalue. The product formula implies it still
satisfies Leibniz, so Theorem 2 kills the nilpotent part. -/

noncomputable section
namespace Monodromy.Torus
open Module Module.End Transfer
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {D T : End k A}

variable [CharZero k] [IsAlgClosed k]

theorem semisimple (H : WeightedCI V) (hD : D ∈ tangent V) : D.IsSemisimple := by
  have := H.finite
  obtain ⟨n,_,s,hs,nil,ss,e⟩ := exists_isNilpotent_isSemisimple (f := D)
  have hc : Commute D s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs rfl
  have hn : IsNilpotent (D - s) := by rwa [e, add_sub_cancel_right]
  have se (α : k) (x : A) (hx : x ∈ D.maxGenEigenspace α) : s x = α • x :=
    apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hx hc ss.isFinitelySemisimple hn
  have h : s ∈ tangent V := by
    refine ⟨polynomial_preserves hD hs, ?_⟩
    intro x y
    revert y
    refine on_generators D (p := fun x => ∀ y, s (x*y) = s x*y + x*s y)
      (fun α x hx y => ?_) (by simp) (fun u v hu hv z => ?_) x
    · refine on_generators D (p := fun y => s (x*y) = s x*y + x*s y)
        (fun β y hy => ?_) (by simp) (fun u v hu hv => ?_) y
      · have xy : x*y ∈ D.maxGenEigenspace (α+β) :=
          eigen_product D D D (LinearMap.mul k A) hD.2 hx hy
        rw [se _ _ xy, se _ _ hx, se _ _ hy, add_smul, smul_mul_assoc, mul_smul_comm]
      · simp only [mul_add, map_add, hu, hv]
        abel
    · simp only [add_mul, map_add, hu, hv]
      abel
  rwa [sub_eq_zero.mp (vanish H ((tangent V).sub_mem hD h) hn)]

/- A nonzero shift cannot stay inside the finite spectrum forever. -/
omit [IsAlgClosed k] in
lemma leaves [FiniteDimensional k A] {α : k} (hα : α ≠ 0) (β : k) (D : End k A) :
    ∃ n : ℕ, ¬ D.HasEigenvalue (n*α + β) := by
  by_contra! h
  let f : ℕ → D.Eigenvalues := fun n => ⟨_,h n⟩
  apply not_injective_infinite_finite f
  intro i j e
  have he : (i : k)*α + β = j*α + β := congrArg Subtype.val e
  exact Nat.cast_injective (mul_right_cancel₀ hα (add_right_cancel he))

theorem nil_of_shift [FiniteDimensional k A] (ss : D.IsSemisimple)
    {α : k} (hα : α ≠ 0) (shift : ∀ β x, x ∈ D.maxGenEigenspace β →
      T x ∈ D.maxGenEigenspace (α+β)) : IsNilpotent T := by
  have nil (β : k) (x : A) (hx : x ∈ D.maxGenEigenspace β) :
      x ∈ T.maxGenEigenspace 0 := by
    have iter (n : ℕ) : (T^n) x ∈ D.maxGenEigenspace (n*α + β) := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, show ((n : k)+1)*α+β =
          α + (n*α+β) by ring]
        exact shift _ _ ih
    obtain ⟨n,hn⟩ := leaves hα β D
    have he := iter n
    rw [ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at he
    have hz : (T^n) x = 0 := by
      by_contra hne
      exact hn (hasEigenvalue_of_hasEigenvector ⟨he,hne⟩)
    exact (mem_maxGenEigenspace _ _ _).mpr ⟨n, by simpa using hz⟩
  refine ⟨finrank k A,LinearMap.ext fun x => ?_⟩
  have h : x ∈ T.maxGenEigenspace 0 :=
    on_generators D (p := fun x => x ∈ T.maxGenEigenspace 0) nil
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) x
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat, zero_smul, sub_zero] at h
  exact h

end Monodromy.Torus
