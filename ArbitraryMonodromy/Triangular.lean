module

public import ArbitraryMonodromy.Exchange

@[expose] public section

/-!
Construct triangular relations in §2. Choose the last nonzero iterate, modulo the
current prefix, of an equation of least remaining weight. A pivot of the same
degree can be replaced by this iterate, preserving regularity and the ideal.
-/

noncomputable section
namespace Monodromy
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I J : Ideal (MvPolynomial ι k)}
    {F : List (MvPolynomial ι k)} {x y : MvPolynomial ι k} {a d : ℤ}

open scoped Classical in
/-- The intrinsic degree on nonzero homogeneous polynomials. -/
def wt (w : ι → ℤ) (x : S) : ℤ :=
  if h : ∃ a, IsWeightedHomogeneous w x a then h.choose else 0

lemma wt_eq (hx : x ≠ 0) (hh : IsWeightedHomogeneous w x a) : wt w x = a := by
  have he : ∃ t, IsWeightedHomogeneous w x t := ⟨_, hh⟩
  unfold wt
  rw [dite_eq_left he]
  exact IsWeightedHomogeneous.inj_right hx he.choose_spec hh

/-- Sorted homogeneous list with a lower bound for all degrees. -/
structure Sorted (w : ι → ℤ) (d : ℤ) (F : List S) : Prop where
  homogeneous : ∀ x ∈ F, IsWeightedHomogeneous w x (wt w x)
  lower : ∀ x ∈ F, d ≤ wt w x
  order : F.Pairwise (fun x y => wt w x ≤ wt w y)

lemma Sorted.weaken (h : Sorted w a F) (le : d ≤ a) : Sorted w d F :=
  ⟨h.homogeneous, fun x hx => le.trans (h.lower x hx), h.order⟩

lemma Sorted.sublist (h : Sorted w d F) {l} (hl : List.Sublist l F) : Sorted w d l :=
  ⟨fun z hz => h.homogeneous z (hl.subset hz), fun z hz => h.lower z (hl.subset hz),
    h.order.sublist hl⟩

lemma Sorted.least (h : Sorted w d (x :: F)) : Sorted w (wt w x) (x :: F) :=
  ⟨h.homogeneous, List.forall_mem_cons.mpr ⟨le_rfl, (List.pairwise_cons.mp h.order).1⟩,
    h.order⟩

lemma Sorted.cons (h : Sorted w (wt w x) F) (hx : IsWeightedHomogeneous w x (wt w x))
    (le : d ≤ wt w x) : Sorted w d (x :: F) :=
  ⟨List.forall_mem_cons.mpr ⟨hx, h.homogeneous⟩,
    List.forall_mem_cons.mpr ⟨le, (h.weaken le).lower⟩,
    List.pairwise_cons.mpr ⟨h.lower, h.order⟩⟩

/-- Exchange a pivot in a regular list and bring the new equation to the front. -/
lemma exchange (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hd : 0 < d) (sort : Sorted w d F) (reg : RegularTail J F)
    (hy : IsWeightedHomogeneous w y d) (hn : y ∉ J) (hi : y ∈ joinList J F) :
    ∃ r : List S, r.length + 1 = F.length ∧ Sorted w d r ∧
      RegularTail J (y :: r) ∧ joinList J (y :: r) = joinList J F := by
  obtain ⟨l, b, r, rfl, hn', hi'⟩ := first_containing hn hi
  have hl := sort.sublist (List.sublist_append_left l (b :: r))
  have hb : b ∈ l ++ b :: r := by simp
  have gr := hJ.join (l := l) (fun z hz => ⟨_, hl.homogeneous z hz⟩)
  obtain ⟨u, hu, he⟩ := pivot hw gr (sort.homogeneous b hb) hy (sort.lower b hb) hn' hi'
  obtain ⟨rl, rb, rr⟩ := RegularTail.append.mp reg
  obtain ⟨ry, eq⟩ := replace_regular rb hu he
  have changed : RegularTail J (l ++ y :: r) :=
    RegularTail.append.mpr ⟨rl, ry, eq.symm ▸ rr⟩
  have sl : List.Sublist (l ++ r) (l ++ b :: r) :=
    (List.Sublist.refl l).append ((List.Sublist.refl r).cons b)
  refine ⟨l ++ r, by simp; omega, sort.sublist sl, ?_, ?_⟩
  · exact RegularTail.front hw hJ
      (fun z hz => ⟨_, hd.trans_le (hl.lower z hz), hl.homogeneous z hz⟩) changed
  · rw [join_cons, join_append, join_cut, eq, join_append J l, join_cons]

variable [Fintype ι] {Y : ι → MvPolynomial ι k}

lemma last_iterate (hn : x ∉ J) (hk : Killed Y x) :
    ∃ n : ℕ, (delta Y ^ n) x ∉ J ∧ delta Y ((delta Y ^ n) x) ∈ J := by
  classical
  have he : ∃ n : ℕ, (delta Y ^ n) x ∈ J := by
    obtain ⟨n, e⟩ := hk
    exact ⟨n, e.symm ▸ J.zero_mem⟩
  have h := Nat.find_spec he
  cases eq : Nat.find he with
  | zero => rw [eq, pow_zero, one_apply_eq_self] at h; contradiction
  | succ n =>
    rw [eq, pow_succ', mul_apply_eq_comp] at h
    exact ⟨n, Nat.find_min he (by omega), h⟩

/-- A relative version of (1). -/
def OrderedOver (J : Ideal S) (F : List S) (Y : ι → S) : Prop :=
  ∀ l h r, F = l ++ h :: r → delta Y h ∈ joinList J l

lemma OrderedOver.cons (ord : OrderedOver (cut J y) F Y) (hy : delta Y y ∈ J) :
    OrderedOver J (y :: F) Y := by
  intro l h r eq
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    rw [join_nil, ← eq.1]; exact hy
  | cons z l =>
    simp only [List.cons_append, List.cons.injEq] at eq
    rw [join_cons, ← eq.1]
    exact ord l _ _ eq.2

theorem triangularize (hw : ∀ i, 0 < w i) (hI : I ≠ ⊤)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i))
    (pres : ∀ z ∈ I, delta Y z ∈ I) (nil : ∀ z, Killed Y z)
    (hJ : GradedIdeal w J) (hd : 0 < d) (sort : Sorted w d F)
    (reg : RegularTail J F) (full : joinList J F = I) :
    ∃ L, L.length = F.length ∧ Sorted w d L ∧ RegularTail J L ∧
      joinList J L = I ∧ OrderedOver J L Y := by
  induction n : F.length using Nat.strong_induction_on generalizing J d F with
  | ind n ih =>
    cases F with
    | nil =>
      exact ⟨[], by omega, sort, reg, full, by simp [OrderedOver]⟩
    | cons h F =>
      have hh := sort.homogeneous h (by simp)
      have hd' := sort.lower h (by simp)
      have hn : h ∉ J := by
        intro hin
        have h1 : (1 : S) ∈ J := reg.1 1 (by rwa [mul_one])
        apply hI
        rw [← full, Ideal.eq_top_iff_one]
        exact Ideal.mem_sup_right h1
      obtain ⟨u, hnu, hdelta⟩ := last_iterate hn (nil h)
      let y := (delta Y ^ u) h
      have hy' : IsWeightedHomogeneous w y (wt w h) := delta_degree hy hh u
      have hwt : wt w y = wt w h := wt_eq (fun he => hnu (show y ∈ J by rw [he]; exact J.zero_mem)) hy'
      have hi : y ∈ joinList J (h :: F) := by
        rw [full]
        unfold y
        clear hwt hy' y hdelta hnu
        induction u with
        | zero =>
          rw [pow_zero, one_apply_eq_self, ← full]
          exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        | succ u hu =>
          rw [pow_succ', mul_apply_eq_comp]
          apply pres
          exact hu
      obtain ⟨r, hr, sr, rr, er⟩ := exchange hw hJ (hd.trans_le hd') sort.least reg hy' hnu hi
      have en : joinList (cut J y) r = I := by rw [← join_cons, er, full]
      obtain ⟨L, len, sl, rl, el, ord⟩ := ih r.length (by omega)
        (hJ.cut hy') (hd.trans_le hd') sr rr.2 en rfl
      refine ⟨y :: L, by simp only [List.length_cons] at *; omega,
        ?_, ⟨rr.1, rl⟩, by rwa [join_cons], ord.cons hdelta⟩
      exact Sorted.cons (by rwa [hwt]) (by rwa [hwt]) (by rwa [hwt])

end Monodromy
