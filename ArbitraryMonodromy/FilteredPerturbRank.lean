module

public import ArbitraryMonodromy.FilteredPerturbGroup

@[expose] public section

/-! The two rank-nullity formulas, one for the perturbed differential
and one for its leading Koszul part. -/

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
open Finset

def pureBetti (w : ι → ℤ) (F : Seq) (n : ℤ) :=
  ∑ i ∈ range (F.length+1), betti w F i (n+i)

def pureRank (w : ι → ℤ) (F : Seq) (n : ℤ) :=
  ∑ i ∈ range (F.length+1), incoming w F i (n+1+i)

def imageRank (n : ℤ) := finrank k (LinearMap.range (P.D n))

def restrictColumns (w : ι → ℤ) (F : Seq) (n : ℤ) :
    columns w F n ≃ₗ[k] ∀ i : Fin (F.length+1), part w F i.val (n+i.val) where
  toFun x i := x i.val
  invFun x i := if h : i < F.length+1 then x ⟨i,h⟩ else 0
  left_inv x := by
    funext i
    dsimp
    split
    · rfl
    · exact (columns_top x i (by omega)).symm
  right_inv x := by funext i; dsimp; rw [ite_eq_left i.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma incoming_top (w : ι → ℤ) (F : Seq) (n : ℤ) :
    incoming w F F.length n = 0 := by
  rw [incoming,boundaries,outside (Or.inr (by omega)),Submodule.map_bot,finrank_bot]

lemma incoming_sum (hf : Homogeneous w F) (n : ℤ) :
    (∑ i ∈ range (F.length+1), incoming w F (i-1) (n+i)) = pureRank w F n := by
  rw [sum_range_succ',pureRank,sum_range_succ]
  simp only [Nat.cast_zero,zero_sub,Nat.cast_succ,add_sub_cancel_right,
    incoming_outside hf (.inl (by decide : (-1:ℤ) < 0)),incoming_top,add_zero]
  apply sum_congr rfl
  intro i _
  rw [show n+(i+1) = n+1+i by omega]

lemma imageRank_prev (e : m+1=n) :
    finrank k (LinearMap.range (P.δ e)) = P.imageRank m := by subst n; rfl

lemma incoming_finrank (n : ℤ) : finrank k (P.incomingSpace n) = P.imageRank (n-1) := by
  let Z := LinearMap.ker (P.D n)
  have he : LinearMap.range (P.δ (sub_add_cancel n 1)) ≤ LinearMap.range Z.subtype := by
    rw [Submodule.range_subtype]
    rintro _ ⟨x,rfl⟩
    exact P.δ_square _ _
  rw [(Submodule.equivMapOfInjective _ Z.subtype_injective (P.incomingSpace n)).finrank_eq,
    incomingSpace,Submodule.map_comap_eq_of_le he,P.imageRank_prev]

variable [Fintype ι] (hw : ∀ i, 0 < w i)
include hw

lemma columns_finite (F : Seq) (n : ℤ) : FiniteDimensional k (columns w F n) := by
  have : ∀ i : Fin (F.length+1), FiniteDimensional k (part w F i.val (n+i.val)) :=
    fun i => finite_part hw F _ _
  exact (restrictColumns w F n).symm.finiteDimensional

lemma columns_rank (F : Seq) (n : ℤ) : finrank k (columns w F n) =
    ∑ i ∈ range (F.length+1), rank w F i (n+i) := by
  have : ∀ i : Fin (F.length+1), FiniteDimensional k (part w F i.val (n+i.val)) :=
    fun i => finite_part hw F _ _
  rw [(restrictColumns w F n).finrank_eq,finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => rank w F i (n+i)) _

lemma perturb_dimensions (n : ℤ) :
    P.β n + P.imageRank (n-1) + P.imageRank n = finrank k (columns w F n) := by
  have := columns_finite hw F n
  have he : P.β n + finrank k (P.incomingSpace n) = finrank k (LinearMap.ker (P.D n)) :=
    (P.incomingSpace n).finrank_quotient_add_finrank
  rw [← P.incoming_finrank,he,add_comm,imageRank,LinearMap.finrank_range_add_finrank_ker]

lemma pure_dimensions (hf : Homogeneous w F) (n : ℤ) :
    pureBetti w F n + pureRank w F (n-1) + pureRank w F n = finrank k (columns w F n) := by
  rw [columns_rank hw]
  simp only [rank_eq hw hf,sum_add_distrib,incoming_sum hf,pureBetti,pureRank,sub_add_cancel]

end Perturbation
end Monodromy.Pure
