module

public import ArbitraryMonodromy.FilteredClosedCompare

@[expose] public section

/-! The indecomposables of the closed polynomial algebra are the
variables of each weight. In positive degrees the decomposable
subspace consists precisely of the forms with no linear terms. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ
variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {g : (free hw).Hom B} {I : Ideal (MvPolynomial ι ℚ)}
  {L : List (MvPolynomial ι ℚ)}

lemma positive_weight (pos : ∀ a, 0 < w a) {d : ι →₀ ℕ} (h : d ≠ 0) :
    0 < Finsupp.weight w d := by
  have hp : ∀ a, 0 < weights w a := fun a => by unfold weights; exact_mod_cast pos a
  have he := weight_pos hp h
  rw [← cast_weight] at he
  exact_mod_cast he

lemma term_weight (p : Poly w n) {d : ι →₀ ℕ} (h : p.val.coeff d ≠ 0) :
    Finsupp.weight w d = n :=
  (show IsWeightedHomogeneous w p.val n from p.property) h

lemma positive_constant (p : Poly w n) (hn : 0 < n) : p.val.coeff 0 = 0 := by
  by_contra he
  have h := term_weight p he
  rw [map_zero] at h
  omega

lemma free_reduced (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a) : (free hw).Reduced where
  degreeZero x := by
    let p : Poly w 0 := x
    refine ⟨p.val.coeff 0,Subtype.ext ?_⟩
    change p.val = p.val.coeff 0 • (1 : S)
    rw [Algebra.smul_def,mul_one]
    change p.val = MvPolynomial.C (p.val.coeff 0)
    ext d
    by_cases h : d = 0
    · simp [h]
    have hn : p.val.coeff d = 0 := by
      by_contra he
      have := term_weight p he
      have := positive_weight pos h
      omega
    classical
    simp [hn,coeff_C,h]
  degreeOne x := by
    rcases parity hw (p:=x.val) (n:=1) x.property with h|h
    · exact (by decide : ¬ Even (1:ℕ)) h |>.elim
    exact Subtype.ext h

lemma no_linear (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a)
    (p : Poly w n) (hn : 0 < n) (h : ∀ a, p.val.coeff (Finsupp.single a 1) = 0) :
    p ∈ (free hw).decomposable n := by
  let inc : (free hw).obj n →ₗ[ℚ] S := (weightedHomogeneousSubmodule ℚ w n).subtype
  have hi : p.val ∈ ((free hw).decomposable n).map inc := by
    rw [as_sum p.val]
    apply Submodule.sum_mem
    intro d hd
    have hm := mem_support_iff.mp hd
    have nd : d ≠ 0 := fun he => hm (he.symm ▸ positive_constant p hn)
    obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr nd
    have hs : Finsupp.single a 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
    obtain ⟨d',hd'⟩ := exists_add_of_le hs
    have ne : d' ≠ 0 := by
      intro hz
      rw [hz,add_zero] at hd'
      exact hm (hd'.symm ▸ h a)
    have ht := term_weight p hm
    rw [hd',map_add,Finsupp.weight_single,one_smul] at ht
    let q : Poly w (Finsupp.weight w d') :=
      ⟨monomial d' (p.val.coeff d),isWeightedHomogeneous_monomial _ _ _ rfl⟩
    refine ⟨_,Submodule.subset_span
      ⟨w a,_,ht,pos a,positive_weight pos ne,variableOf w a,q,rfl⟩,?_⟩
    change monomial (Finsupp.single a 1) (1:ℚ) * monomial d' (p.val.coeff d) =
      monomial d (p.val.coeff d)
    rw [monomial_mul_monomial,one_mul,← hd']
  obtain ⟨x,hx,he⟩ := hi
  exact (show x = p from Subtype.ext he) ▸ hx

lemma no_split_single (a : ι) (d d' : ι →₀ ℕ) (h : d+d' = Finsupp.single a 1) :
    d = 0 ∨ d' = 0 := by
  by_contra! hne
  let v : ι → ℤ := fun _ => 1
  have hd := weight_pos (w:=v) (fun _ => by exact Int.zero_lt_one) hne.1
  have hd' := weight_pos (w:=v) (fun _ => by exact Int.zero_lt_one) hne.2
  have he := congrArg (Finsupp.weight v) h
  rw [map_add,Finsupp.weight_single,one_smul] at he
  change _ = (1:ℤ) at he
  omega

lemma product_coefficient (p : Poly w i) (q : Poly w j) (hi : 0 < i)
    (hj : 0 < j) (a : ι) :
    (p.val*q.val).coeff (Finsupp.single a 1) = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro d hd
  rcases no_split_single a d.1 d.2 (Finset.mem_antidiagonal.mp hd) with he|he
  · rw [he,positive_constant p hi,zero_mul]
  · rw [he,positive_constant q hj,mul_zero]

def linear (hw : ∀ a, Even (w a)) (n : ℕ) :
    (free hw).obj n →ₗ[ℚ] ({a // w a = n} → ℚ) :=
  LinearMap.pi fun a => (lcoeff ℚ (Finsupp.single a.val 1)).comp
    (weightedHomogeneousSubmodule ℚ w n).subtype

lemma linear_apply (hw : ∀ a, Even (w a)) (p : Poly w n) (a : {a // w a = n}) :
    linear hw n p a = p.val.coeff (Finsupp.single a.val 1) := rfl

lemma linear_ker (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a) (hn : 0 < n) :
    (free hw).decomposable n = LinearMap.ker (linear hw n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext a
    exact product_coefficient (w:=w) (i:=i) (j:=j) x y hi hj a.val
  · intro p hp
    apply no_linear hw pos _ hn
    intro a
    by_contra he
    have ht := term_weight (w:=w) (n:=n) p he
    rw [Finsupp.weight_single,one_smul] at ht
    exact he (congrFun (LinearMap.mem_ker.mp hp) ⟨a,ht⟩)

lemma linear_onto [Fintype ι] (hw : ∀ a, Even (w a)) (n : ℕ) :
    Function.Surjective (linear hw n) := by
  classical
  let x (a : {a // w a = n}) : Poly w n :=
    ⟨X a.val,by rcases a with ⟨a,rfl⟩; exact isWeightedHomogeneous_X ℚ w a⟩
  intro y
  refine ⟨∑ a, y a • x a,?_⟩
  erw [map_sum]
  funext a
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · erw [map_smul,Pi.smul_apply,linear_apply]
    change y a * (X a.val : S).coeff (Finsupp.single a.val 1) = y a
    rw [coeff_X_same,mul_one]
  · intro b _ h
    erw [map_smul,Pi.smul_apply,linear_apply]
    change y b * (X b.val : S).coeff (Finsupp.single a.val 1) = 0
    rw [coeff_X,ite_eq_right,mul_zero]
    intro he
    have := (Finsupp.single_eq_single_iff _ _ _ _).mp he
    exact h (Subtype.ext ((this.resolve_right (by simp)).1.symm))
  · simp

def variablesQ [Fintype ι] (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a)
    (hn : 0 < n) :
    (free hw).Q n ≃ₗ[ℚ] ({a // w a = n} → ℚ) :=
  (Submodule.quotEquivOfEq _ _ (linear_ker hw pos hn)).trans
    ((linear hw n).quotKerEquivOfSurjective (linear_onto hw n))

end Monodromy.PL.Closed
