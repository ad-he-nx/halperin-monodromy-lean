module

public import ArbitraryMonodromy.Sequences

@[expose] public section

/-! Elimination of a linear term by a graded polynomial substitution.
A variable of degree d cannot occur in another monomial of weight d
unless the monomial is the variable itself. -/

namespace Monodromy.Elimination
open MvPolynomial
variable {ι κ k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
local notation "T" => MvPolynomial κ k
variable {w : ι → ℤ} {v : κ → ℤ} {d : ℤ} {f : MvPolynomial ι k}

lemma homogeneous_map (p : S →ₐ[k] T) (hp : ∀ i, IsWeightedHomogeneous v (p (X i)) (w i))
    (hf : IsWeightedHomogeneous w f d) : IsWeightedHomogeneous v (p f) d := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | monomial a r ha =>
    rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod, ← ha, Finsupp.weight_apply, Finsupp.sum]
    apply IsWeightedHomogeneous.C_mul
    apply IsWeightedHomogeneous.prod
    intro i _
    rw [map_pow]
    exact (hp i).pow _

lemma solve (hw : ∀ j, 0 < w j) (hf : IsWeightedHomogeneous w f d)
    {i : ι} (h : f.coeff (Finsupp.single i 1) ≠ 0) :
    ∃ (g : S) (c : k), IsWeightedHomogeneous w g (w i) ∧ i ∉ g.vars ∧
      f = C c * (X i - g) ∧ c ≠ 0 := by
  classical
  let c := f.coeff (Finsupp.single i 1)
  have hc : c ≠ 0 := h
  have he := hf h
  rw [Finsupp.weight_single, one_smul] at he
  subst d
  let g := X i - C c⁻¹ * f
  refine ⟨g,c,(isWeightedHomogeneous_X _ _ _).sub (hf.C_mul _),?_,?_,hc⟩
  · have nz : g.coeff (Finsupp.single i 1) = 0 := by
      simp [g, coeff_single_X, coeff_C_mul, c, h]
    intro hi
    obtain ⟨a, ha, hi⟩ := (mem_vars_iff_mem_support _).mp hi
    have le : Finsupp.single i 1 ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    obtain ⟨b,hb⟩ := exists_add_of_le le
    have hg : IsWeightedHomogeneous w g (w i) :=
      (isWeightedHomogeneous_X _ _ _).sub (hf.C_mul _)
    have hw' := hg (mem_support_iff.mp ha)
    rw [hb, map_add, Finsupp.weight_single, one_smul] at hw'
    by_cases hz : b = 0
    · exact mem_support_iff.mp ha (by rw [hb,hz,add_zero,nz])
    have := weight_pos hw hz
    omega
  · rw [show X i - g = C c⁻¹ * f from sub_sub_cancel _ _, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_mul]

structure Substitution (w : ι → ℤ) (v : κ → ℤ) (f : S) where
  down : S →ₐ[k] T
  up : T →ₐ[k] S
  down_grade : ∀ i, IsWeightedHomogeneous v (down (X i)) (w i)
  up_grade : ∀ j, IsWeightedHomogeneous w (up (X j)) (v j)
  right : ∀ y, down (up y) = y
  kernel : ∀ x, down x = 0 ↔ x ∈ Ideal.span {f}

lemma same_vars {g : S} {A : Type*} [CommRing A] [Algebra k A] {a b : S →ₐ[k] A}
    (h : ∀ j ∈ g.vars, a (X j) = b (X j)) : a g = b g := by
  refine hom_congr_vars (f₁ := a.toRingHom) (f₂ := b.toRingHom) ?_ (fun i hi _ => h i hi) rfl
  ext c
  exact (a.commutes c).trans (b.commutes c).symm

theorem substitution (hw : ∀ j, 0 < w j) (hf : IsWeightedHomogeneous w f d)
    {i : ι} (h : f.coeff (Finsupp.single i 1) ≠ 0) :
    Nonempty (Substitution w (fun j : {j // j ≠ i} => w j.val) f) := by
  classical
  obtain ⟨g,c,hg,hi,ef,hc⟩ := solve hw hf h
  let σ := {j // j ≠ i}
  let v : σ → ℤ := fun j => w j.val
  let up : MvPolynomial σ k →ₐ[k] S := aeval (fun j => X j.val)
  let kill : S →ₐ[k] MvPolynomial σ k := aeval (fun j => if h : j ≠ i then X ⟨j,h⟩ else 0)
  let down : S →ₐ[k] MvPolynomial σ k :=
    aeval (fun j => if h : j ≠ i then X ⟨j,h⟩ else kill g)
  have upX (j : σ) : up (X j) = X j.val := aeval_X _ _
  have downX (j : ι) (hj : j ≠ i) : down (X j) = X (⟨j,hj⟩ : σ) := by
    simp [down,hj]
  have at_i : down (X i) = kill g := by simp [down]
  have eq : up (kill g) = g := by
    change (up.comp kill) g = (AlgHom.id k S) g
    apply same_vars
    intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [kill, hn, upX]
  have dk : down g = kill g := by
    apply same_vars
    intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [kill, hn, downX]
  have zero : down f = 0 := by rw [ef, map_mul, map_sub, at_i, dk, sub_self, mul_zero]
  refine ⟨⟨down,up,?_,?_,?_,?_⟩⟩
  · intro j
    by_cases hj : j ≠ i
    · rw [downX j hj]
      exact isWeightedHomogeneous_X k v _
    · rw [not_ne_iff.mp hj, at_i]
      apply homogeneous_map kill _ hg
      intro a
      by_cases ha : a ≠ i
      · simp only [kill, aeval_X, dite_eq_left ha]
        exact isWeightedHomogeneous_X k v _
      · simp only [kill, aeval_X, dite_eq_right ha]
        exact isWeightedHomogeneous_zero _ _ _
  · intro j
    rw [upX]
    exact isWeightedHomogeneous_X _ _ _
  · have e : down.comp up = AlgHom.id k (MvPolynomial σ k) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, upX, downX j.val j.property]
      rfl
    exact fun y => DFunLike.congr_fun e y
  · let Q := Ideal.span {f}
    let q := Ideal.Quotient.mkₐ k Q
    have sub : X i - g ∈ Q := by
      have hq : C c * (X i - g) ∈ Q := ef ▸ (Ideal.subset_span (Set.mem_singleton f))
      have H := Q.mul_mem_left (C c⁻¹) hq
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at H
    have e : q.comp (up.comp down) = q := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      by_cases hj : j = i
      · rw [hj, at_i, eq]
        exact (Ideal.Quotient.eq.mpr sub).symm
      rw [downX j hj, upX]
    intro x
    constructor
    · intro hx
      have he := DFunLike.congr_fun e x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hx, map_zero, map_zero] at he
      exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
    · intro hx
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, zero, zero_mul]

end Monodromy.Elimination
