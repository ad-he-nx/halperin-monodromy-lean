module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
Descent of a nonempty affine system of matrix equations stable under the
Galois group. The set of equations may be infinite. A solution of smallest
support is fixed because a distinct conjugate would allow elimination of
a nonzero entry without adding any new ones.
-/

noncomputable section
namespace Monodromy.Descent
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem fixed_matrix (P : Matrix ι κ K → Prop)
    (exists_sol : ∃ U, P U)
    (affine : ∀ U V, P U → P V → ∀ c : K, P (U - c • (U - V)))
    (stable : ∀ U, P U → ∀ σ : K ≃ₐ[k] K, P (U.map σ)) :
    ∃ B : Matrix ι κ k, P (B.map (algebraMap k K)) := by
  classical
  let supp (U : Matrix ι κ K) := Finset.univ.filter fun ij : ι × κ => U ij.1 ij.2 ≠ 0
  have ha : ∃ n : ℕ, ∃ U, P U ∧ (supp U).card = n := by
    obtain ⟨U,h⟩ := exists_sol
    exact ⟨_,U,h,rfl⟩
  obtain ⟨U,hU,minU⟩ := Nat.find_spec ha
  have fix (i : ι) (j : κ) : U i j ∈ Set.range (algebraMap k K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    by_contra hn
    have hu : U i j ≠ 0 := by intro e; exact hn (by rw [e,map_zero])
    let c := U i j / (U i j - σ (U i j))
    let W := U - c • (U - U.map σ)
    have hw : P W := affine U _ hU (stable U hU σ) c
    have hz : W i j = 0 := by
      simp only [W,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,c]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hn)),sub_self]
    have lt : supp W ⊂ supp U := by
      constructor
      · intro ij hij
        simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and] at hij ⊢
        intro e
        apply hij
        simp [W,e]
      · intro le
        have h := le (show (i,j) ∈ supp U by simp [supp,hu])
        simp [supp,hz] at h
    have ge := Nat.find_min' ha (show ∃ V, P V ∧ (supp V).card = (supp W).card from ⟨W,hw,rfl⟩)
    exact (not_lt_of_ge (minU.trans_le ge)) (Finset.card_lt_card lt)
  choose b hb using fix
  have eq : (Matrix.of b).map (algebraMap k K) = U := Matrix.ext hb
  exact ⟨Matrix.of b,eq.symm ▸ hU⟩

variable {G : Type*} [DecidableEq ι]

/-- Joint Galois stability of the pair of representations is enough.
For a rational form, one takes h to be the conjugate of g under σ⁻¹. -/
def StablePair (k : Type*) [Field k] [Algebra k K]
    (X : G → Matrix ι ι K) (Y : G → Matrix κ κ K) : Prop :=
  ∀ (σ : K ≃ₐ[k] K) (g : G), ∃ h : G, (X h).map σ = X g ∧ (Y h).map σ = Y g

def Retracts (X : G → Matrix ι ι K) (Y : G → Matrix κ κ K)
    (F : Matrix κ ι K) (U : Matrix ι κ K) : Prop :=
  U * F = 1 ∧ ∀ g, U * Y g = X g * U

theorem descend (X : G → Matrix ι ι K) (Y : G → Matrix κ κ K) (F : Matrix κ ι k)
    (pair : StablePair k X Y)
    (sol : ∃ U, Retracts X Y (F.map (algebraMap k K)) U) :
    ∃ R : Matrix ι κ k, Retracts X Y (F.map (algebraMap k K)) (R.map (algebraMap k K)) := by
  apply fixed_matrix _ sol
  · intro U V hu hv c
    constructor
    · rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_mul,hu.1,hv.1,sub_self,smul_zero,sub_zero]
    · intro g
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_mul,hu.2,hv.2,
        Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sub]
  · intro U hu σ
    have fix : (F.map (algebraMap k K)).map σ = F.map (algebraMap k K) :=
      Matrix.ext fun i j => σ.commutes _
    constructor
    · have h := congrArg (fun A : Matrix ι ι K => A.map σ) hu.1
      simpa only [Matrix.map_mul,fix,Matrix.map_one _ (map_zero σ) (map_one σ)] using h
    · intro g
      obtain ⟨h,hx,hy⟩ := pair σ g
      have e := congrArg (fun A : Matrix ι κ K => A.map σ) (hu.2 h)
      simpa only [Matrix.map_mul,hx,hy] using e

end Monodromy.Descent
