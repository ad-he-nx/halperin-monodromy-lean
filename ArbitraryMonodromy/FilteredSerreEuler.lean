module

public import ArbitraryMonodromy.FilteredPageEuler
public import ArbitraryMonodromy.FilteredScalarProduct
public import ArbitraryMonodromy.DescendTransgression
public import ArbitraryMonodromy.SullivanComparison
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! The Serre Euler product formula for contractible total space and
simply connected base. Both the fibre and the base need only have
finite-dimensional cohomology in finitely many degrees. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Filtered Module TensorProduct Monodromy.Pure
universe u
variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X)

def tensorSecond (k : Type u) [Field k] (p q : ℕ) [FiniteDimensional k (H k X p)] :
    H k (fibre π b) q ⊗[k] H k X p ≃ₗ[k] (T k π).E 2 (p,q) :=
  (UCT.equiv X p _).trans (h.scalarSecond b k p q).symm

variable (dx : ∀ p, FiniteDimensional k (H k X p))
    (db : ∀ q, FiniteDimensional k (H k (fibre π b) q))

include h dx db in
theorem finite_second (i : Index) : FiniteDimensional k ((T k π).E 2 i) ∧
    (T k π).dimension 2 i = numbers k X i.1 * numbers k (fibre π b) i.2 := by
  obtain ⟨p,q⟩ := i
  cases p with
  | negSucc p =>
    have := outside π k 2 (.negSucc p) q (.inl (by omega))
    exact ⟨inferInstance,by simp [dimension,numbers];exact (finrank_zero_iff (R:=k)).mpr this⟩
  | ofNat p =>
    cases q with
    | negSucc q =>
      have := outside π k 2 p (.negSucc q) (.inr (by omega))
      exact ⟨inferInstance,by simp [dimension,numbers];exact (finrank_zero_iff (R:=k)).mpr this⟩
    | ofNat q =>
      let e := h.tensorSecond b k p q
      exact ⟨e.finiteDimensional,e.finrank_eq.symm.trans (by
        rw [Module.finrank_tensorProduct,mul_comm];rfl)⟩

lemma zero_rank (k : Type u) [Field k] (Z : Type u) [TopologicalSpace Z]
    [PathConnectedSpace Z] : numbers k Z 0 = 1 := by
  let e : k ≃ₗ[k] H k Z 0 :=
    LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (oneH k Z))
      ⟨Contractible.one_injective (Classical.arbitrary Z),degree_zero⟩
  exact e.finrank_eq.symm.trans (finrank_self k)

variable [ContractibleSpace Y]

omit [SimplyConnectedSpace X] in
lemma stable_euler (dx : ∀ i, FiniteDimensional k ((T k π).E 2 i))
    (hf : (Function.support ((T k π).dimension 2)).Finite) :
    (T k π).pageEuler 2 = ((T k π).dimension 2 (0,0) : ℤ) := by
  obtain ⟨d,hd⟩ := (hf.image Filtered.total).bddAbove
  let n := d.toNat
  have hn : d ≤ (n:ℤ) := by unfold n; omega
  have hz (i : Index) (hi : i ≠ (0,0)) : Subsingleton ((T k π).E (n+2) i) := by
    obtain ⟨p,q⟩ := i
    by_cases h : p < 0 ∨ q < 0
    · exact outside π k _ p q h
    by_cases ht : p+q ≤ d
    · apply eventual
      · unfold Stable; simp only;omega
      · have : p ≠ 0 ∨ q ≠ 0 := by by_contra! h; exact hi (Prod.ext h.1 h.2)
        omega
    apply advance_zero (t:=2) _ (by omega)
    have he : (T k π).dimension 2 (p,q) = 0 := by
      by_contra he
      exact ht (hd (Set.mem_image_of_mem Filtered.total
        (show (p,q) ∈ Function.support ((T k π).dimension 2) from he)))
    exact (finrank_zero_iff (R:=k)).mp he
  let e := prevRange (T k π) 0 0 n
    (fun r hr _ => outside π k r _ _ (.inl (by omega)))
    (fun r hr _ => outside π k r _ _ (.inr (by omega)))
  rw [((T k π).pageEuler_eq dx hf n).2.2,pageEuler]
  rw [finsum_eq_single _ (0,0) (fun i hi => by
    have := hz i hi
    simp [weightedRank,dimension];exact (finrank_zero_iff (R:=k)).mpr this)]
  simp [weightedRank,dimension,e.finrank_eq]

include h dx db in
theorem euler_product [PathConnectedSpace (fibre π b)]
    (fx : (Function.support (numbers k X)).Finite)
    (fb : (Function.support (numbers k (fibre π b))).Finite) :
    euler (numbers k X) * euler (numbers k (fibre π b)) = 1 := by
  have hd : (T k π).dimension 2 =
      fun i : Index => numbers k X i.1 * numbers k (fibre π b) i.2 :=
    funext fun i => (h.finite_second b dx db i).2
  have hf : (Function.support ((T k π).dimension 2)).Finite := by
    rw [hd]; exact product_support fx fb
  have he := stable_euler (π:=π) (fun i => (h.finite_second b dx db i).1) hf
  unfold pageEuler at he
  rw [hd,product_euler fx fb] at he
  change _ = (↑(numbers k X 0 * numbers k (fibre π b) 0) : ℤ) at he
  rw [zero_rank,zero_rank,one_mul,Nat.cast_one] at he
  exact he

end Monodromy.Singular.Fib.SerreLifting
