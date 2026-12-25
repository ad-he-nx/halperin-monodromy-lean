module

public import ArbitraryMonodromy.Elimination

@[expose] public section

/-! The definition of a weighted Artinian complete intersection used in
the paper. Only a homogeneous regular sequence of the correct length and
a graded isomorphism are requested. The minimal presentation is a theorem. -/

namespace Monodromy
open MvPolynomial
universe u v
variable {k ι : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A}

/-- A finite-dimensional commutative graded algebra presented by a positive
weighted polynomial ring and a homogeneous regular sequence of the same
length as the number of variables. -/
structure WeightedCI (V : ℤ → Submodule k A) : Prop where
  finite : FiniteDimensional k A
  presentation : ∃ (ι : Type u) (_ : Fintype ι) (w : ι → ℤ) (F : List (MvPolynomial ι k)),
    (∀ i, 0 < w i) ∧ (∀ f ∈ F, ∃ d : ℤ, IsWeightedHomogeneous w f d) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial ι k) F ∧ F.length = Fintype.card ι ∧
    Nonempty (GradedIso V (piece w (Ideal.ofList F)))

def HasMinimalModel (V : ℤ → Submodule k A) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (w : ι → ℤ) (I : Ideal (MvPolynomial ι k))
    (F : List (MvPolynomial ι k)), Presentation w I F ∧ F.length = Fintype.card ι ∧
    Nonempty (GradedIso V (piece w I))

theorem RegularList.minimize {ι : Type u} [Fintype ι] {w : ι → ℤ} {F : List (MvPolynomial ι k)}
    (H : RegularList w F) (square : F.length = Fintype.card ι)
    (e : GradedIso V (piece w (Ideal.ofList F))) : HasMinimalModel V := by
  classical
  by_cases mi : Minimal (Ideal.ofList F)
  · obtain ⟨L, len, P⟩ := H.sort mi
    exact ⟨ι, _, w, _, L, P, len.trans square, ⟨e⟩⟩
  obtain ⟨f, hf, i, hi⟩ := H.linear mi
  obtain ⟨d,hd⟩ := H.homogeneous f hf
  obtain ⟨p⟩ := Elimination.substitution H.positive hd hi
  obtain ⟨l,r,he⟩ := List.append_of_mem hf
  subst F
  have perm : (l ++ f :: r).Perm (f :: (l ++ r)) := List.perm_middle
  obtain ⟨H', ⟨q⟩⟩ := p.eliminate (H.permute perm) (fun j => H.positive j.val)
  rw [ofList_perm perm] at e
  have card : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j => j = i)
  apply RegularList.minimize H' _ (e.trans q)
  rw [List.length_map, card, ← square]
  simp
termination_by F.length
decreasing_by simp [he]

theorem WeightedCI.minimize (H : WeightedCI V) : HasMinimalModel V := by
  obtain ⟨ι,_,w,F,pos,hom,reg,len,⟨e⟩⟩ := H.presentation
  exact (RegularList.of_regular pos hom reg).minimize len e

theorem WeightedCI.quotient [Fintype ι] {w : ι → ℤ} {F : List (MvPolynomial ι k)}
    [FiniteDimensional k (MvPolynomial ι k ⧸ Ideal.ofList F)]
    (pos : ∀ i, 0 < w i) (hom : ∀ f ∈ F, ∃ d : ℤ, IsWeightedHomogeneous w f d)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial ι k) F)
    (len : F.length = Fintype.card ι) : WeightedCI (piece w (Ideal.ofList F)) :=
  ⟨inferInstance, ι, _, w, F, pos, hom, reg, len, ⟨GradedIso.refl _⟩⟩

end Monodromy
