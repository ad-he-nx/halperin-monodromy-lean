module

public import ArbitraryMonodromy.Sharpness
public import ArbitraryMonodromy.Theorems

@[expose] public section

/-! The boundary example has the same graded complete-intersection
hypotheses as the main theorem, apart from the strict length bound. -/

noncomputable section
namespace Monodromy.Powers
open MvPolynomial Module
universe u

theorem weighted {ι k : Type u} [Field k] [Fintype ι] {w : ι → ℤ} {n : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 < n i) : WeightedCI (piece w (ideal k n)) := by
  let l := (Finset.univ : Finset ι).toList
  have he := ideal_eq k n (l := l) (by simp [l])
  have reg : RingTheory.Sequence.IsRegular (MvPolynomial ι k) (equations k n l) := by
    refine ⟨(regular k n (Finset.nodup_toList _)).weak,?_⟩
    change (⊤ : Ideal (MvPolynomial ι k)) ≠ Ideal.ofList (equations k n l) * ⊤
    rw [Ideal.mul_top,he]
    exact Ne.symm (proper k hn)
  have := finite_dimensional k n
  refine ⟨this,ι,inferInstance,w,equations k n l,hw,?_,reg,by simp [equations,l],?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨_,(isWeightedHomogeneous_X _ _ _).pow _⟩
  · rw [he]
    exact ⟨GradedIso.refl _⟩

lemma even_piece {ι k : Type*} [Field k] {w : ι → ℤ} (I : Ideal (MvPolynomial ι k))
    (hw : ∀ i, Even (w i)) {d : ℤ} (hd : Odd d) : piece w I d = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_piece.mp ha
  have he : z = 0 := by
    ext m
    change z.coeff m = 0
    by_contra hn
    have hm := hz hn
    have ev : Even (Finsupp.weight w m) := by
      rw [Finsupp.weight_apply,Finsupp.sum]
      apply Finset.even_sum
      intro i _
      rw [nsmul_eq_mul]
      exact (hw i).mul_left _
    rw [hm,Int.even_iff] at ev
    rw [Int.odd_iff] at hd
    omega
  rw [he,map_zero]

end Monodromy.Powers

namespace Monodromy.Projective
open MvPolynomial Module

abbrev relation (k : Type) [Field k] (p : ℕ) := Powers.ideal k (fun _ : Unit => p)
abbrev Ring (k : Type) [Field k] (p : ℕ) := MvPolynomial Unit k ⧸ relation k p
def grade (k : Type) [Field k] (p : ℕ) := piece (fun _ : Unit => 2) (relation k p)

variable (k : Type) [Field k] (p : ℕ)

def x : grade k p 2 := ⟨Ideal.Quotient.mk _ (X ()),
  mem_piece.mpr ⟨X (), isWeightedHomogeneous_X k (fun _ => 2) (), rfl⟩⟩

lemma cyclic (z : grade k p 2) : ∃ c : k, z = c • x k p := by
  obtain ⟨f,hf,he⟩ := mem_piece.mp z.property
  have hm (m : Unit →₀ ℕ) (hm : f.coeff m ≠ 0) : m = Finsupp.single () 1 := by
    have H := hf hm
    have hs : m = Finsupp.single () (m ()) := by apply Finsupp.ext; intro i; cases i; simp
    rw [hs,Finsupp.weight_single,nsmul_eq_mul] at H
    exact hs.trans (by rw [show m () = 1 by omega])
  let a := Finsupp.single () 1
  have eq : f = f.coeff a • X () := by
    ext m
    by_cases h : a = m
    · subst m
      simp [a, X,smul_monomial,coeff_monomial]
    · have h0 : f.coeff m = 0 := by_contra fun hn => h (hm m hn).symm
      simp [h0,X,smul_monomial,coeff_monomial,show m ≠ Finsupp.single () 1 from Ne.symm h]
  refine ⟨f.coeff a,Subtype.ext ?_⟩
  change z.val = f.coeff a • Ideal.Quotient.mkₐ k (relation k p) (X ())
  rw [← map_smul,← eq]
  exact he.symm

variable [CharP k p] [hp : Fact p.Prime]

theorem x_ne : x k p ≠ 0 := by
  obtain ⟨D,_,e,_⟩ := Powers.derivative (fun _ : Unit => 2) (n := fun _ => p)
    (fun _ => hp.out.pos) () (CharP.cast_eq_zero k p)
  have : Nontrivial (Ring k p) := Ideal.Quotient.nontrivial_iff.mpr (Powers.proper _ (fun _ => hp.out.pos))
  intro h
  change D (x k p).val = 1 at e
  rw [h,Submodule.coe_zero,map_zero] at e
  exact zero_ne_one e

theorem sharp :
    WeightedCI (grade k p) ∧ (∀ i, Odd i → grade k p i = ⊥) ∧ finrank k (Ring k p) = p ∧
      ∃ D : Derivation k (Ring k p) (Ring k p), Transfer.Shift (grade k p) 2 D.toLinearMap ∧ D ≠ 0 := by
  refine ⟨Powers.weighted (fun _ => (by decide : (0 : ℤ) < 2)) (fun _ => hp.out.pos),
    fun _ hi => Powers.even_piece _ (fun _ => ⟨1,rfl⟩) hi, ?_⟩
  exact Powers.boundary k p

end Monodromy.Projective
