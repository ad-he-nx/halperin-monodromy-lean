module

public import ArbitraryMonodromy.ProjectiveRatios
public import ArbitraryMonodromy.Zariski

@[expose] public section

/-! The identity component for the Zariski topology of matrix entries
and inverse matrix entries preserves every line of the common eigenbasis. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {ι : Type b} [Fintype ι]
    (P : GradedAction k G A) (B : Basis ι k A)

abbrev origin := Zariski.component P.functions (1 : G)

def line (j : ι) : Set G := {g | ∀ i : ι, i ≠ j → coeff P B i (B j) g = 0}

lemma line_apply {j : ι} {g : G} (h : g ∈ line P B j) :
    P.rep g (B j) = coeff P B j (B j) g • B j := by
  classical
  conv => lhs; rw [← B.sum_repr (P.rep g (B j))]
  refine Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)
  have he : B.repr (P.rep g (B j)) i = 0 := h i hi
  rw [he,zero_smul]

omit [Fintype ι] in
lemma unit_line (j : ι) : (1 : G) ∈ line P B j := by
  classical
  intro i hi
  simp [coeff,Basis.coord_apply,hi]

lemma line_ne {j : ι} {g : G} (h : g ∈ line P B j) : coeff P B j (B j) g ≠ 0 := by
  intro he
  have E := P.rep.inv_self_apply g (B j)
  rw [line_apply P B h,he,zero_smul,map_zero] at E
  exact B.ne_zero j E.symm

lemma line_clopen [CharZero k] {δ : ι → ℤ} (ad : Adapted B δ P.grade)
    (j : ι) (eig : B j ∈ common P.grade) : @IsClopen G (space P.functions) (line P B j) := by
  let := space P.functions
  let X := {i : ι // i ≠ j}
  let f := fun i => coeff P B i (B j)
  have ef (i) : f i ∈ P.functions := regular_coeff P B _ _
  constructor
  swap
  · have eq : line P B j =
        {g | f j g ≠ 0} ∩ ⋂ i : X, {g | f j g ≠ 0 ∧ f i.val g = 0} := by
      ext g
      constructor
      · intro h
        have hn := line_ne P B h
        exact ⟨hn,Set.mem_iInter.mpr fun i => ⟨hn,h i.val i.property⟩⟩
      · exact fun h i hi => (Set.mem_iInter.mp h.2 ⟨i,hi⟩).2
    rw [eq]
    exact (basic _ (ef j)).inter (isOpen_iInter_of_finite fun i : X =>
      ratio_open _ (ef i.val) (ef j) (ratios P B ad j eig _ _))
  · have eq : line P B j = ⋂ i : X, {g | f i.val g = 0} := by
      ext g
      exact ⟨fun h => Set.mem_iInter.mpr fun i => h _ i.property,
        fun h i hi => Set.mem_iInter.mp h ⟨i,hi⟩⟩
    rw [eq]
    exact isClosed_iInter fun i : X => Zariski.zero _ (ef i.val)

def Diagonal : Prop := ∀ g ∈ origin P, ∀ i, P.rep g (B i) = coeff P B i (B i) g • B i

theorem diagonalize [CharZero k] [IsAlgClosed k] (H : WeightedCI P.grade) :
    ∃ (ι : Type v) (_ : Fintype ι) (B : Basis ι k A) (δ : ι → ℤ),
      Adapted B δ P.grade ∧ Diagonal P B := by
  obtain ⟨ι,ft,B,δ,ad,eig⟩ := eigenbasis H
  refine ⟨ι,ft,B,δ,ad,fun g hg i => ?_⟩
  let := space P.functions
  exact line_apply P B ((line_clopen P B ad i (eig i)).connectedComponent_subset
    (unit_line P B i) hg)

namespace Diagonal
variable {P B} (h : Diagonal P B)
include h

omit [Fintype ι] in
lemma inverse (g : origin P) (i : ι) :
    coeff P B i (B i) g.val * backward P B (B.coord i) i g.val = 1 := by
  classical
  have e := P.rep.inv_self_apply g.val (B i)
  rw [h _ g.property i,map_smul] at e
  have e' := congrArg (B.coord i) e
  rw [map_smul,smul_eq_mul] at e'
  exact e'.trans (by simp [Basis.coord_apply])

omit [Fintype ι] in
def weight (i : ι) : Additive (origin P → kˣ) :=
  Additive.ofMul fun g => ⟨_,_,h.inverse g i,(mul_comm _ _).trans (h.inverse g i)⟩

end Diagonal
end Monodromy.Torus
