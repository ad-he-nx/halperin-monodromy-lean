module

public import ArbitraryMonodromy.Residue
public import ArbitraryMonodromy.Presentation

@[expose] public section

/-!
Specialization on each finite coefficient ring. The operator pol t is defined
on all polynomials for convenience. Its algebraic laws hold eventually for
any fixed finite diagram. It is never treated as a field homomorphism on k.
-/

noncomputable section
namespace Monodromy.Spread
open Filter MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {F : List (MvPolynomial ι k)} {d : ℤ}

def Defined (t : Finset k) (x : S) : Prop :=
  ∃ y : MvPolynomial ι (R t), MvPolynomial.map (incl t) y = x

open scoped Classical in
def pol (t : Finset k) (x : S) : MvPolynomial ι (K t) :=
  if h : Defined t x then MvPolynomial.map (reduce t) h.choose else 0

@[simp] lemma pol_map (t : Finset k) (x : MvPolynomial ι (R t)) :
    pol t (MvPolynomial.map (incl t) x) = MvPolynomial.map (reduce t) x := by
  have H : Defined t (MvPolynomial.map (incl t) x) := ⟨x, rfl⟩
  rw [pol, dite_eq_left H]
  congr 1
  exact MvPolynomial.map_injective _ (show Function.Injective (incl t) from
    Subtype.val_injective) H.choose_spec

lemma defined (x : S) : ∀ᶠ t : Finset k in atTop, Defined t x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_contains a] with t ht
    exact ⟨C (⟨a, ht⟩ : R t), by rw [map_C]; rfl⟩
  | add x y hx hy =>
    filter_upwards [hx, hy] with t ⟨x', hx'⟩ ⟨y', hy'⟩
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩
  | mul_X x i hx =>
    filter_upwards [hx] with t ⟨x', hx'⟩
    exact ⟨x' * X i, by rw [map_mul, hx', map_X]⟩

lemma support (t : Finset k) (x : S) : (pol t x).support ⊆ x.support := by
  by_cases h : Defined t x
  · obtain ⟨y, rfl⟩ := h
    rw [pol_map, support_map_of_injective _ (show Function.Injective (incl t) from
      Subtype.val_injective)]
    exact support_map_subset _ _
  · simp [pol, h]

lemma homogeneous {x : S} (hx : IsWeightedHomogeneous w x d) (t : Finset k) :
    IsWeightedHomogeneous w (pol t x) d :=
  fun _ ha => hx (mem_support_iff.mp (support t x (mem_support_iff.mpr ha)))

lemma survives {x : S} (hx : x ≠ 0) : ∀ᶠ t : Finset k in atTop, pol t x ≠ 0 := by
  obtain ⟨a, ha⟩ := support_nonempty.mpr hx
  filter_upwards [defined x, eventually_contains (x.coeff a)⁻¹] with t ⟨y, e⟩ ht
  subst x
  rw [mem_support_iff, coeff_map] at ha
  rw [coeff_map] at ht
  let c : R t := ⟨_, ht⟩
  have he : y.coeff a * c = 1 := by
    apply Subtype.val_injective
    exact mul_inv_cancel₀ ha
  have H := congrArg (reduce t) he
  rw [map_mul, map_one] at H
  intro hz
  have H0 := congrArg (fun z : MvPolynomial ι (K t) => z.coeff a) hz
  simp [pol_map, coeff_map] at H0
  rw [H0, zero_mul] at H
  exact zero_ne_one H

@[simp] lemma zero (t : Finset k) : pol t (0 : S) = 0 := by
  simpa only [map_zero] using pol_map t (0 : MvPolynomial ι (R t))

@[simp] lemma one (t : Finset k) : pol t (1 : S) = 1 := by
  simpa only [map_one] using pol_map t (1 : MvPolynomial ι (R t))

@[simp] lemma var (t : Finset k) (i : ι) : pol t (X i) = X i := by
  simpa only [map_X] using pol_map t (X i)

@[simp] lemma mono (t : Finset k) (a : ι →₀ ℕ) :
    pol t (monomial a 1) = monomial a 1 := by
  simpa only [map_monomial, map_one] using pol_map t (monomial a 1)

lemma constant (x : k) : ∀ᶠ t : Finset k in atTop, ∃ c : K t, pol t (C x : S) = C c := by
  filter_upwards [eventually_contains x] with t ht
  refine ⟨reduce t ⟨x, ht⟩, ?_⟩
  change pol t (C (incl t ⟨x, ht⟩) : S) = _
  simpa only [map_C] using pol_map t (C (⟨x, ht⟩ : R t) : MvPolynomial ι (R t))

lemma add (x y : S) : ∀ᶠ t : Finset k in atTop, pol t (x + y) = pol t x + pol t y := by
  filter_upwards [defined x, defined y] with t ⟨a, ex⟩ ⟨b, ey⟩
  subst x y
  rw [← map_add, pol_map, pol_map, pol_map, map_add]

lemma sub (x y : S) : ∀ᶠ t : Finset k in atTop, pol t (x - y) = pol t x - pol t y := by
  filter_upwards [defined x, defined y] with t ⟨a, ex⟩ ⟨b, ey⟩
  subst x y
  rw [← map_sub, pol_map, pol_map, pol_map, map_sub]

lemma mul (x y : S) : ∀ᶠ t : Finset k in atTop, pol t (x * y) = pol t x * pol t y := by
  filter_upwards [defined x, defined y] with t ⟨a, ex⟩ ⟨b, ey⟩
  subst x y
  rw [← map_mul, pol_map, pol_map, pol_map, map_mul]

lemma sum {β : Type*} (s : Finset β) (g : β → S) :
    ∀ᶠ t : Finset k in atTop, pol t (∑ i ∈ s, g i) = ∑ i ∈ s, pol t (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [ih, add (g a) (∑ i ∈ s, g i)] with t h e
    rw [e, h]

lemma diff (i : ι) (x : S) :
    ∀ᶠ t : Finset k in atTop, pol t (pderiv i x) = pderiv i (pol t x) := by
  filter_upwards [defined x] with t ⟨a, ex⟩
  subst x
  rw [pderiv_map, pol_map, pol_map, pderiv_map]

lemma member {x : S} (hx : x ∈ Ideal.ofList F) :
    ∀ᶠ t : Finset k in atTop, pol t x ∈ Ideal.ofList (F.map (pol t)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact Eventually.of_forall fun _ => Ideal.subset_span (List.mem_map_of_mem hx)
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy, add x y] with t h g e
    rw [e]
    exact Ideal.add_mem _ h g
  | smul a x _ hx =>
    filter_upwards [hx, mul a x] with t h e
    rw [smul_eq_mul, e]
    exact Ideal.mul_mem_left _ _ h

variable [Fintype ι]
lemma row_eq (Y : ι → S) (x : S) :
    ∀ᶠ t : Finset k in atTop, pol t (row 1 x Y) = row 1 (pol t x) (pol t ∘ Y) := by
  simp only [row, pow_one, Function.comp_apply]
  filter_upwards [sum Finset.univ (fun i => pderiv i x * Y i),
    eventually_all.mpr (fun i => mul (pderiv i x) (Y i)),
    eventually_all.mpr (fun i => diff i x)] with t e h g
  simp only [e, h, g]

lemma ordered {Y : ι → S} (ord : Ordered F Y) :
    ∀ᶠ t : Finset k in atTop, Ordered (F.map (pol t)) (pol t ∘ Y) := by
  suffices ∀ xs ys, F = xs ++ ys → ∀ᶠ t : Finset k in atTop, ∀ l h r,
      ys.map (pol t) = l ++ h :: r →
      row 1 h (pol t ∘ Y) ∈ Ideal.ofList (xs.map (pol t) ++ l) by
    simpa [Ordered] using this [] F rfl
  intro xs ys
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    intro he
    filter_upwards [member (ord xs a ys he), row_eq Y a,
      ih (xs ++ [a]) (by simp [he])] with t h g htail
    intro l b r e
    cases l with
    | nil =>
      simp only [List.map_cons, List.nil_append, List.cons.injEq] at e
      rw [← e.1, ← g, List.append_nil]
      exact h
    | cons v l =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      simpa [e.1] using htail l b r e.2

end Monodromy.Spread
