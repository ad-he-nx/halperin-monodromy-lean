module

public import ArbitraryMonodromy.FilteredPerturbRank

@[expose] public section

/-! The leading differential gives a lower bound for each differential
rank. Filter the image by the first nonvanishing exterior component.
The projection of each successive layer contains every homogeneous
boundary of that index. -/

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

def imageTail (n : ℤ) (i : ℕ) : Submodule k (columns w F (n+1)) where
  carrier := {x | x ∈ LinearMap.range (P.D n) ∧ ∀ j < i, x j = 0}
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun j hj => by
    rw [Pi.add_apply,hx.2 j hj,hy.2 j hj,zero_add]⟩
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1,fun j hj => by
    rw [Pi.smul_apply,hx.2 j hj,smul_zero]⟩

lemma imageTail_zero (n : ℤ) : P.imageTail n 0 = LinearMap.range (P.D n) :=
  le_antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx,by simp⟩)

def leadingMap (n : ℤ) (i : ℕ) :
    P.imageTail n i →ₗ[k] space F where
  toFun x := (x.val i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma leading_kernel (n : ℤ) (i : ℕ) :
    (LinearMap.ker (P.leadingMap n i)).map (P.imageTail n i).subtype =
      P.imageTail n (i+1) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x.property.1,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact x.property.2 j lt
    · exact Subtype.ext hx
  · intro x hx
    refine ⟨⟨x,hx.1,fun j hj => hx.2 j (by omega)⟩,?_,rfl⟩
    exact congrArg Subtype.val (hx.2 i (Nat.lt_succ_self _))

lemma leading_image (n : ℤ) (i : ℕ) :
    boundaries w F i (n+1+i) ≤ LinearMap.range (P.leadingMap n i) := by
  rintro _ ⟨a,ha,rfl⟩
  have hm : a ∈ part w F ↑(i+1) (n+↑(i+1)) := by
    rw [Nat.cast_succ,show n+(i+1) = n+1+i by omega]
    exact ha
  let y : columns w F n :=
    Pi.single (M := fun j : ℕ => part w F j (n+j)) (i+1) ⟨a,hm⟩
  have hy : ∀ j ≤ i, y j = 0 := fun j hj => Pi.single_eq_of_ne (by omega) _
  refine ⟨⟨P.D n y,LinearMap.mem_range_self _ _,P.δ_of_zero rfl i y hy⟩,?_⟩
  change (P.D n y i).val = d F a
  rw [P.leading n i y (fun j hj => hy j hj.le),show y (i+1) = _ from Pi.single_eq_same _ _]

variable [Fintype ι] (hw : ∀ i, 0 < w i)
include hw

lemma tail_rank_bound (n : ℤ) (i : ℕ) :
    incoming w F i (n+1+i) + finrank k (P.imageTail n (i+1)) ≤ finrank k (P.imageTail n i) := by
  have := columns_finite hw F (n+1)
  have he := (P.leadingMap n i).finrank_range_add_finrank_ker
  rw [(Submodule.equivMapOfInjective _ (P.imageTail n i).subtype_injective
    (LinearMap.ker _)).finrank_eq,P.leading_kernel] at he
  exact (Nat.add_le_add_right (Submodule.finrank_mono (P.leading_image n i)) _).trans_eq he

theorem rank_bound (n : ℤ) : pureRank w F n ≤ P.imageRank n := by
  have H (j : ℕ) : (∑ i ∈ range j, incoming w F i (n+1+i)) +
      finrank k (P.imageTail n j) ≤ P.imageRank n := by
    induction j with
    | zero => rw [sum_range_zero,zero_add,P.imageTail_zero]; exact le_rfl
    | succ i ih =>
      rw [sum_range_succ,add_assoc]
      exact (Nat.add_le_add_left (P.tail_rank_bound hw n i) _).trans ih
  exact (Nat.le_add_right _ _).trans (H (F.length+1))

def excess (n : ℤ) := P.imageRank n - pureRank w F n

lemma perturb_excess (hf : Homogeneous w F) (n : ℤ) :
    pureBetti w F n = P.β n + P.excess (n-1) + P.excess n := by
  have h := (P.perturb_dimensions hw n).trans (pure_dimensions hw hf n).symm
  have := P.rank_bound hw n
  have := P.rank_bound hw (n-1)
  unfold excess
  omega

end Perturbation
end Monodromy.Pure
