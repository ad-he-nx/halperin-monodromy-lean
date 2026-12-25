module

public import ArbitraryMonodromy.SingularSemi

@[expose] public section

/-! Prism homotopies on semisimplicial maps. No degeneracy operation is
required on the source or target. -/

noncomputable section
namespace Monodromy.Singular.Semi
open LocalSystems CategoryTheory Finset
universe u v w b c r s
variable {S : Semi.{v}} {T : Semi.{w}}

structure PrismData (f g : Map S T) where
  cell : ∀ {n}, S.obj n → ℕ → T.obj (n+1)
  left : ∀ {n} (x : S.obj (n+1)) {i j : ℕ}, i ≤ n → j ≤ i →
    T.face (cell x (i+1)) j = cell (S.face x j) i
  right : ∀ {n} (x : S.obj (n+1)) {i j : ℕ}, i ≤ n → i < j →
    T.face (cell x i) (j+1) = cell (S.face x j) i
  middle : ∀ {n} (x : S.obj n) {i : ℕ}, i < n →
    T.face (cell x i) (i+1) = T.face (cell x (i+1)) (i+1)
  start : ∀ {n} (x : S.obj n), T.face (cell x 0) 0 = g.app x
  stop : ∀ {n} (x : S.obj n), T.face (cell x n) (n+1) = f.app x

namespace Theory
variable {k : Type u} [Field k] {V : ModuleCat.{u} k}
    {X : Type b} [TopologicalSpace X] {Y : Type c} [TopologicalSpace Y]
    {DX : CochainData.{u,b,r} k X} {DY : CochainData.{u,c,s} k Y}
    (A : Theory V S DX) (B : Theory V T DY)
    {f g : Map S T} (P : PrismData f g) {n : ℕ}

def K (n : ℕ) (x : (DY.C (n+1)).obj (constant Y V)) : (DX.C n).obj (constant X V) :=
  (A.ev n).symm fun a => ∑ i ∈ range (n+1), (-1:k)^i • B.ev (n+1) x (P.cell a i)

lemma ev_K (x : (DY.C (n+1)).obj (constant Y V)) (a : S.obj n) :
    A.ev n (A.K B P n x) a = ∑ i ∈ range (n+1), (-1:k)^i • B.ev (n+1) x (P.cell a i) := by
  rw [K,LinearEquiv.apply_symm_apply]

lemma K_zero : A.K B P n 0 = 0 := by
  apply (A.ev n).injective
  funext a
  simp [ev_K]

lemma homotopy_zero (x : (DY.C 0).obj (constant Y V)) :
    A.K B P 0 (DY.d 0 _ x) = A.pre B g 0 x - A.pre B f 0 x := by
  apply (A.ev 0).injective
  funext a
  simp only [ev_K,B.d,map_sub,Pi.sub_apply,ev_pre,sum_range_succ,range_zero,
    sum_empty,zero_add,pow_zero,pow_one,one_smul,neg_one_smul,← sub_eq_add_neg,P.start,P.stop]

lemma homotopy_next (x : (DY.C (n+1)).obj (constant Y V)) :
    A.K B P (n+1) (DY.d (n+1) _ x) + DX.d n _ (A.K B P n x) =
      A.pre B g (n+1) x - A.pre B f (n+1) x := by
  apply (A.ev (n+1)).injective
  funext u
  let a := fun i j => B.ev (n+1) x (T.face (P.cell u i) j)
  let b := fun i j => B.ev (n+1) x (P.cell (S.face u j) i)
  have he := Prism.cancel k (n := n+1) a b (by
    intro i hi j hj
    exact congrArg (B.ev (n+1) x) (P.left u (by omega) hj)) (by
    intro i hi j hj
    exact congrArg (B.ev (n+1) x) (P.right u (by omega) hj)) (by
    intro i hi
    exact congrArg (B.ev (n+1) x) (P.middle u hi))
  simp only [a,b,P.start,P.stop] at he
  simp only [map_add,Pi.add_apply,map_sub,Pi.sub_apply,ev_pre,ev_K,A.d,B.d,smul_sum,
    smul_smul,← pow_add]
  rw [sum_comm (s := range (n+2)) (t := range (n+1))]
  refine Eq.trans ?_ he
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm j i]

include P in
theorem homotopy (n : ℕ) : A.induce B f n = A.induce B g n := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := DY.onto n (constant Y V) x
  rw [induce_toH,induce_toH]
  have hz : DY.d n _ z.val = 0 := z.property
  cases n with
  | zero =>
    apply congrArg (DX.toH _ _)
    apply Subtype.ext
    have e := A.homotopy_zero B P z.val
    rw [hz,K_zero] at e
    exact (sub_eq_zero.mp e.symm).symm
  | succ n =>
    symm
    rw [← sub_eq_zero,← map_sub,CochainData.zero_iff]
    refine ⟨A.K B P n z.val,?_⟩
    have e := A.homotopy_next B P (n := n) z.val
    rw [hz,K_zero,zero_add] at e
    exact e

theorem bijective {i : Map S T} {r : Map T S}
    (left : PrismData (ident S) (r.comp i)) (right : PrismData (ident T) (i.comp r)) (n : ℕ) :
    Function.Bijective (A.induce B i n) := by
  have h₁ := A.homotopy A left n
  have h₂ := B.homotopy B right n
  rw [A.induce_comp B,A.induce_ident] at h₁
  rw [B.induce_comp A,B.induce_ident] at h₂
  exact ⟨Function.LeftInverse.injective (f := A.induce B i n) (g := B.induce A r n)
    (fun x => LinearMap.congr_fun h₂.symm x),
    Function.RightInverse.surjective (f := A.induce B i n) (g := B.induce A r n)
      (fun x => LinearMap.congr_fun h₁.symm x)⟩

end Theory
end Monodromy.Singular.Semi
