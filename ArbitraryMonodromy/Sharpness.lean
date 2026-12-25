module

public import ArbitraryMonodromy.PowerCollapse

@[expose] public section

/-!
Two pieces of the strict bound example in §5. At length p a derivative
survives on k[x]/(x^p). In a first quadrant spectral sequence supported
on even fibre rows, loss of a nonzero (0,2) term forces d₃ to be nonzero.
The Chern class and edge calculations for the actual fibration are separate.
-/

namespace Monodromy.Powers
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {n : ι → ℕ}

lemma preserves (i : ι) (zero : (n i : k) = 0) (f : S) (hf : f ∈ ideal k n) :
    pderiv i f ∈ ideal k n := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases h : j = i
    · subst j
      have H : (n i : S) = 0 := by
        simpa only [map_natCast, map_zero] using congrArg (C : k →+* S) zero
      rw [pderiv_pow, H, zero_mul, zero_mul]
      exact Ideal.zero_mem _
    · rw [pderiv_pow, pderiv_X_of_ne h, mul_zero]
      exact Ideal.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, pderiv_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ ih)

theorem derivative (w : ι → ℤ) (hn : ∀ i, 0 < n i) (i : ι) (zero : (n i : k) = 0) :
    ∃ D : Derivation k (S ⧸ ideal k n) (S ⧸ ideal k n),
      HasShift w (w i) D ∧ D (Ideal.Quotient.mk _ (X i)) = 1 ∧ D ≠ 0 := by
  let I := ideal k n
  let q := Ideal.Quotient.mkₐ k I
  have surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  have H (x : S) (h : q x = 0) : q (pderiv i x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (preserves i zero x (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let D := Derivation.liftOfSurjective (d := pderiv i) surj H
  have e (x : S) : D (q x) = q (pderiv i x) := Derivation.liftOfSurjective_apply surj H x
  have ev : D (q (X i)) = 1 := by rw [e, pderiv_X_self, map_one]
  refine ⟨D, ?_, ev, ?_⟩
  · intro d x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.mp hx
    exact mem_piece.mpr ⟨_, homogeneous_pderiv hf i, (e f).symm⟩
  · intro h
    have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (proper k hn)
    rw [h, zero_apply] at ev
    exact zero_ne_one ev

theorem boundary (k : Type*) [Field k] (p : ℕ) [CharP k p] [hp : Fact p.Prime] :
    let A := MvPolynomial Unit k ⧸ ideal k (fun _ : Unit => p)
    finrank k A = p ∧ ∃ D : Derivation k A A, HasShift (fun _ : Unit => 2) 2 D ∧ D ≠ 0 := by
  refine ⟨by rw [dimension, Fintype.prod_unique], ?_⟩
  obtain ⟨D, sh, _, ne⟩ := derivative (fun _ : Unit => 2) (n := fun _ => p)
    (fun _ => hp.out.pos) () (CharP.cast_eq_zero k p)
  exact ⟨D, sh, ne⟩

end Monodromy.Powers

namespace Monodromy.Pages
open CategoryTheory CategoryTheory.Limits
universe u v w
variable {k : Type u} [Field k] {C : Type v} {E : Family.{u,v,w} k C}

lemma persist {M : C} {a i : ℤ} {n : ℕ}
    (incoming : IsZero (term E n M (a - number n) (i - (1 - number n))))
    (outgoing : d E n M a i = 0) :
    IsZero (term E (n+1) M a i) ↔ IsZero (term E n M a i) := by
  let P := (E M).page (number n) (ge_two n)
  let c := ComplexShape.up' (number n, 1 - number n)
  let x := (a, i)
  let y := (a - number n, i - (1 - number n))
  let z := (a + number n, i + (1 - number n))
  have hprev : c.prev x = y := by
    apply c.prev_eq'
    rw [ComplexShape.up'_Rel]
    ext <;> simp [x, y]
  have hnext : c.next x = z := c.next_eq' (by rw [ComplexShape.up'_Rel]; rfl)
  have f : P.d y x = 0 := incoming.eq_of_src _ _
  have g : P.d x z = 0 := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_zero]
    exact outgoing
  have := P.isIso_homologyπ y x hprev f
  let e := (E M).iso (number n) (number (n+1)) x (by unfold number; omega) (ge_two n)
  exact (e.symm ≪≫ (asIso (P.homologyπ x)).symm ≪≫ P.iCyclesIso x z hnext g).isZero_iff

theorem forced_d3 (support : EvenRows E) (M : C)
    (quadrant : ∀ a i, a < 0 → IsZero (term E 0 M a i))
    (start : ¬ IsZero (term E 0 M 0 2)) (lost : ∃ n, IsZero (term E n M 0 2)) :
    d E 1 M 0 2 ≠ 0 := by
  intro h
  have quiet (n : ℕ) : d E n M 0 2 = 0 := by
    by_cases h0 : n = 0
    · subst n
      exact parity support 0 (by rw [Int.even_iff]; decide) _ _ _
    by_cases h1 : n = 1
    · exact h1.symm ▸ h
    have ht : IsZero (target E n M 0 2) :=
      propagate (support M _ _ (.inl (by unfold number; omega))) n
    exact DFunLike.ext _ _ fun _ => (ModuleCat.isZero_iff_subsingleton.mp ht).elim _ _
  obtain ⟨n, hn⟩ := lost
  induction n with
  | zero => exact start hn
  | succ n ih =>
    exact ih ((persist (propagate (quadrant _ _ (by unfold number; omega)) n) (quiet n)).mp hn)

end Monodromy.Pages
