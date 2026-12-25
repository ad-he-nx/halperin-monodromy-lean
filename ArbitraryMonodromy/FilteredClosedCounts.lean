module

public import ArbitraryMonodromy.FilteredClosedMinimal

@[expose] public section

/-! Counting indecomposables in a finite tower of odd-generator
extensions. The degree of each new generator is one less than the
weight of its differential. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ
variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {g : (free hw).Hom B} {I : Ideal (MvPolynomial ι ℚ)}
  {L : List (MvPolynomial ι ℚ)}

open Module

inductive Sizes : DGA ℚ → List ℕ → DGA ℚ → Prop
  | nil (A : DGA ℚ) : Sizes A [] A
  | cons {A B : DGA ℚ} {n : ℕ} (z : A.Z (n+1)) (h : Odd n) (r : A.Reduced)
      (u : A.unit ≠ 0) {ns : List ℕ} (tail : Sizes (DGA.single z).adjoin ns B) :
      Sizes A (n :: ns) B

def Degrees (w : ι → ℕ) (L : List S) (ns : List ℕ) : Prop :=
  List.Forall₂ (fun p n => Odd n ∧ 1 < n ∧ IsWeightedHomogeneous w p (n+1)) L ns

lemma Tower.sizes (T : Tower f L g) (pos : ∀ a, 0 < w a)
    (h : NoTerms L) (ha : MinimalStage A) (hc : NoClosedOne B) :
    ∃ ns, Degrees w L ns ∧ Sizes A ns B := by
  induction T with
  | nil => exact ⟨[],.nil,.nil _⟩
  | @cons A B n f p hn L g tail ih =>
    have hz : (image f _ p).val ∈ A.decomposable (n+1) :=
      f.map_decomposable (no_linear hw pos p (by omega) (h _ List.mem_cons_self))
    have hi := first_excluded (z:=image f _ p) ha.unit ha.reduced hz hn (tail.no_closed hc)
    obtain ⟨ns,hns,hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (ha.step pos p (h _ List.mem_cons_self) hn (tail.no_closed hc)) hc
    exact ⟨n::ns,.cons ⟨hn,hi,p.property⟩ hns,.cons _ hn ha.reduced ha.unit hs⟩

def Count (A : DGA ℚ) (i c : ℕ) : Prop :=
  FiniteDimensional ℚ (A.Q i) ∧ finrank ℚ (A.Q i) = c

lemma Count.transport {c : ℕ} (h : Count A i c) (e : A.Q i ≃ₗ[ℚ] B.Q i) :
    Count B i c := by
  have := h.1
  exact ⟨e.finiteDimensional,e.finrank_eq.symm.trans h.2⟩

lemma Count.add {c : ℕ} (h : Count A i c) (e : (A.Q i × ℚ) ≃ₗ[ℚ] B.Q i) :
    Count B i (c+1) := by
  have := h.1
  exact ⟨e.finiteDimensional,by rw [← e.finrank_eq,finrank_prod,finrank_self,h.2]⟩

lemma Sizes.count {ns : List ℕ} (T : Sizes A ns B) {c : ℕ} (h : Count A i c) :
    Count B i (c + ns.count i) := by
  induction T generalizing c with
  | nil => simpa
  | @cons A B n z hn r u ns _ ih =>
    simp only [List.count_cons,beq_iff_eq]
    by_cases he : n = i
    · subst n
      rw [ite_eq_left rfl,← add_assoc,add_right_comm]
      exact ih (h.add (DGA.Hirsch.same z hn r u))
    rw [ite_eq_right he,add_zero]
    exact ih (h.transport (DGA.Hirsch.other z hn (Ne.symm he)))

def multiplicity (w : ι → ℕ) (ns : List ℕ) (i : ℕ) : ℕ :=
  Nat.card {a // w a = i} + ns.count i

lemma Sizes.polynomial_count [Fintype ι] {ns : List ℕ}
    (T : Sizes (free hw) ns B) (pos : ∀ a, 0 < w a) (hi : 0 < i) :
    Count B i (multiplicity w ns i) := by
  classical
  apply T.count
  let e := variablesQ hw pos hi
  exact ⟨e.symm.finiteDimensional,by rw [e.finrank_eq,finrank_pi,Nat.card_eq_fintype_card]⟩

lemma multiplicity_above [Fintype ι] (w : ι → ℕ) (ns : List ℕ)
    (hi : max (Finset.univ.sup w) (ns.toFinset.sup id) < i) :
    multiplicity w ns i = 0 := by
  classical
  have he : IsEmpty {a // w a = i} := ⟨fun a => by
    have := Finset.le_sup (f:=w) (Finset.mem_univ a.val)
    rw [a.property] at this
    omega⟩
  have ho : i ∉ ns := fun hm => by
    have : i ≤ ns.toFinset.sup id := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hm)
    omega
  rw [multiplicity,Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff.mpr he,List.count_eq_zero_of_not_mem ho,add_zero]

end Monodromy.PL.Closed
