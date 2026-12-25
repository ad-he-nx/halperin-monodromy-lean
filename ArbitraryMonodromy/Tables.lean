module

public import ArbitraryMonodromy.Spread
public import ArbitraryMonodromy.HomogeneousBasis

@[expose] public section

/-!
Preserving the multiplication table for multiplication by each variable
and an expansion of 1 suffices to specialize a spanning set. This only
uses finitely many ideal memberships, even for quotients of unbounded
polynomial rings.
-/

noncomputable section
namespace Monodromy.Spread
open MvPolynomial Hilbert Filter Module
variable {ι β k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {F : List (MvPolynomial ι k)} {I : Ideal (MvPolynomial ι k)} {b : β → MvPolynomial ι k}

def space (I : Ideal S) (b : β → S) := Submodule.span k (Set.range (family I b))

lemma closed_span (unit : (1 : S ⧸ I) ∈ space I b)
    (table : ∀ i j, family I b j * Ideal.Quotient.mk I (X i) ∈ space I b) :
    space I b = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a =>
    have e : Ideal.Quotient.mk I (C a) = a • (1 : S ⧸ I) := by
      rw [Algebra.smul_def a (1 : S ⧸ I), mul_one]
      exact Ideal.Quotient.mk_algebraMap k I a
    rw [e]
    exact Submodule.smul_mem _ _ unit
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mul_X x i hx =>
    rw [map_mul]
    suffices ∀ z ∈ space I b, z * Ideal.Quotient.mk I (X i) ∈ space I b from this _ hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact table i j
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

variable [Fintype β]

lemma finite_span (sp : space I b = ⊤) :
    FiniteDimensional k (S ⧸ I) ∧ finrank k (S ⧸ I) ≤ Fintype.card β := by
  unfold space at sp
  constructor
  · exact ⟨sp ▸ Submodule.fg_span (R := k) (Set.finite_range (family I b))⟩
  · have H := finrank_range_le_card (R := k) (family I b)
    change finrank k (Submodule.span _ _) ≤ _ at H
    rwa [sp, finrank_top] at H

lemma in_space {x : S} (hx : Ideal.Quotient.mk (Ideal.ofList F) x ∈ space (Ideal.ofList F) b) :
    ∀ᶠ t : Finset k in atTop, Ideal.Quotient.mk (Ideal.ofList (F.map (pol t))) (pol t x) ∈
      space (Ideal.ofList (F.map (pol t))) (pol t ∘ b) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  let g := fun j => C (c j) * b j
  have H : (∑ j, g j) - x ∈ Ideal.ofList F := by
    apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mkₐ k (Ideal.ofList F) _ = _
    have e (j) : g j = c j • b j := by rw [Algebra.smul_def]; rfl
    simp only [map_sum, e, map_smul]
    exact hc
  filter_upwards [member H, sub (∑ j, g j) x, sum Finset.univ g,
    eventually_all.mpr (fun j => mul (C (c j)) (b j)),
    eventually_all.mpr (fun j => constant (ι := ι) (c j))] with t ht he hs hm ht'
  rw [he, hs] at ht
  rw [← Ideal.Quotient.eq.mpr ht, map_sum]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨a, ha⟩ := ht' j
  unfold g
  rw [hm, ha]
  let J := Ideal.ofList (F.map (pol t))
  have e : C a * pol t (b j) = a • pol t (b j) := by rw [Algebra.smul_def]; rfl
  rw [e]
  change Ideal.Quotient.mkₐ (K t) J (a • pol t (b j)) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem spanning [Finite ι] (sp : space (Ideal.ofList F) b = ⊤) :
    ∀ᶠ t : Finset k in atTop,
      space (Ideal.ofList (F.map (pol t))) (pol t ∘ b) = ⊤ := by
  have H (x : S) : Ideal.Quotient.mk (Ideal.ofList F) x ∈ space (Ideal.ofList F) b := by
    rw [sp]; trivial
  filter_upwards [in_space (H 1), eventually_all.mpr (fun i : ι =>
    eventually_all.mpr (fun j => in_space (H (b j * X i)))),
    eventually_all.mpr (fun i : ι => eventually_all.mpr (fun j => mul (b j) (X i)))]
    with t unit table hm
  apply closed_span
  · simpa only [one, map_one] using unit
  · intro i j
    simpa only [hm, var, map_mul, family, Function.comp_apply] using table i j

end Monodromy.Spread
