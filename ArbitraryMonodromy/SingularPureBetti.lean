module

public import ArbitraryMonodromy.SingularPurePolynomial
public import ArbitraryMonodromy.PureRank

@[expose] public section

/-! Exterior degree zero homology recovers the polynomial quotient in
each weight. The kernel computation is independent of regularity. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {w : ι → ℤ}

def polynomialClass (w : ι → ℤ) (F : Seq) (n : ℤ) :
    part w F 0 n →ₗ[k] (S ⧸ relations F) :=
  (Ideal.Quotient.mkₐ k (relations F)).toLinearMap.comp
    ((readPoly F).comp (part w F 0 n).subtype)

lemma polynomialClass_apply {n : ℤ} (x : part w F 0 n) :
    polynomialClass w F n x = Ideal.Quotient.mk _ (readPoly F x.val) := rfl

lemma polynomialClass_range (w : ι → ℤ) (F : Seq) (n : ℤ) :
    LinearMap.range (polynomialClass w F n) = piece w (relations F) n := by
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_range,mem_piece]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,read_mem x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨_,insert_mem F hx⟩,?_⟩
    rw [polynomialClass_apply]
    exact congrArg (Ideal.Quotient.mk _) (read_insert F x)

lemma polynomialClass_kernel (hf : Homogeneous w F) (n : ℤ) :
    (LinearMap.ker (polynomialClass w F n)).map (part w F 0 n).subtype =
      boundaries w F 0 n := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Ideal.Quotient.mk (relations F) (readPoly F x.val) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    exact (boundary_iff hf x.property).mp hx
  · intro hx
    have mem : x ∈ part w F 0 n := (boundaries_le hf hx).1
    refine ⟨⟨x,mem⟩,?_,rfl⟩
    change Ideal.Quotient.mk (relations F) (readPoly F x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (boundary_iff hf mem).mpr hx

theorem betti_zero [Fintype ι] (hw : ∀ i, 0 < w i) (hf : Homogeneous w F) (n : ℤ) :
    betti w F 0 n = Hilbert.dim w (Ideal.ofList (F.map Prod.fst)) n := by
  have := finite_part hw F 0 n
  have e := (polynomialClass w F n).finrank_range_add_finrank_ker
  rw [polynomialClass_range,(Submodule.equivMapOfInjective _
    (part w F 0 n).subtype_injective (LinearMap.ker _)).finrank_eq,
    polynomialClass_kernel hf] at e
  change Hilbert.dim w (relations F) n + incoming w F 0 n = rank w F 0 n at e
  rw [rank_eq hw hf,incoming_outside (i := 0-1) hf (Or.inl (by decide)),add_zero] at e
  exact (Nat.add_right_cancel e).symm

end Monodromy.Pure
