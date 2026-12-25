module

public import ArbitraryMonodromy.RationalForms

@[expose] public section

/-! Transporting a homogeneous presentation and a basis through a field
extension. Hilbert comparison gives both regularity and independence. -/

noncomputable section
namespace Monodromy.Extension
open MvPolynomial Hilbert Transfer Module
universe u v
variable {ι k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {β : Type v} {w : ι → ℤ} {δ : β → ℤ} {b : β → MvPolynomial ι k}

abbrev extend := MvPolynomial.map (σ := ι) (algebraMap k K)
abbrev equations (F : List (MvPolynomial ι k)) := F.map (extend K)
abbrev ideal (F : List (MvPolynomial ι k)) := Ideal.ofList (equations K F)
abbrev model (F : List (MvPolynomial ι k)) := MvPolynomial ι K ⧸ ideal K F

variable (F : List (MvPolynomial ι k))

def inc : (MvPolynomial ι k ⧸ Ideal.ofList F) →+* model K F :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (extend K)) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    induction hx using Submodule.span_induction with
    | mem f hf => exact Ideal.subset_span (List.mem_map_of_mem hf)
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact Ideal.add_mem _ hf hg
    | smul a f _ hf => rw [smul_eq_mul,map_mul]; exact Ideal.mul_mem_left _ _ hf)

lemma inc_mk (f : MvPolynomial ι k) :
    inc K F (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (extend K f) := rfl

lemma inc_scalar (c : k) (x : MvPolynomial ι k ⧸ Ideal.ofList F) :
    inc K F (c • x) = algebraMap k K c • inc K F x := by
  rw [Algebra.smul_def c x,Algebra.smul_def (algebraMap k K c) (inc K F x),map_mul,← Ideal.Quotient.mk_algebraMap k _ c,inc_mk]
  change Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k K) (C c)) * _ = _
  rw [map_C]
  rfl

lemma homogeneous {x : MvPolynomial ι k} {d : ℤ} (h : IsWeightedHomogeneous w x d) :
    IsWeightedHomogeneous w (extend K x) d := by
  intro m hm
  rw [extend,coeff_map] at hm
  exact h (fun hz => hm (by rw [hz,map_zero]))

variable {F}

lemma spanning (sp : Spread.space (Ideal.ofList F) b = ⊤) :
    Spread.space (ideal K F) (extend K ∘ b) = ⊤ := by
  have H (x) : inc K F x ∈ Spread.space (ideal K F) (extend K ∘ b) := by
    have hx : x ∈ Spread.space (Ideal.ofList F) b := by rw [sp]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨j,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [inc_scalar]; exact Submodule.smul_mem _ _ hx
  apply Spread.closed_span
  · simpa only [map_one] using H 1
  · intro i j
    have e := H (family (Ideal.ofList F) b j * Ideal.Quotient.mk _ (X i))
    rw [map_mul,inc_mk,extend,map_X] at e
    exact e

variable [Fintype β] [Fintype ι]

theorem basis (P : Presentation w (Ideal.ofList F) F)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family (Ideal.ofList F) b)) = ⊤)
    (li : LinearIndependent k (family (Ideal.ofList F) b)) (j : β) :
    RingTheory.Sequence.IsRegular (MvPolynomial ι K) (equations K F) ∧
    ∃ B : Basis β K (model K F), ⇑B = family (ideal K F) (extend K ∘ b) ∧
      Adapted B δ (piece w (ideal K F)) := by
  have st := spanning K (F := F) (b := b) sp
  have ht : ∀ i, IsWeightedHomogeneous w ((extend K ∘ b) i) (δ i) :=
    fun i => homogeneous K (hb i)
  have gr : GradedIdeal w (ideal K F) := by
    have h := (graded_bot (k := K) w).join (l := equations K F) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact ⟨_,homogeneous K (P.sorted.homogeneous x hx)⟩)
    simpa only [joinList,sup_bot_eq] using h
  have card := grade_card P.graded hb sp li
  have hm : Matches w F (extend K) := fun x hx =>
    ⟨_,lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (P.sorted.lower x hx),
      P.sorted.homogeneous x hx,homogeneous K (P.sorted.homogeneous x hx)⟩
  obtain ⟨reg,eq⟩ := Hilbert.compare P.positive hm P.regular
    (fun d => (grade_bound gr ht st d).trans_eq (card d).symm)
  have lit := independent gr ht st (fun d => (eq d).trans (card d))
  refine ⟨⟨reg,?_⟩,adapted_basis gr ht st lit⟩
  change (⊤ : Ideal (MvPolynomial ι K)) ≠ ideal K F * ⊤
  rw [Ideal.mul_top]
  intro e
  exact lit.ne_zero j (Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← e]; trivial))

end Monodromy.Extension
