module

public import ArbitraryMonodromy.SingularGeneratorMinimal

@[expose] public section

/-! The projection to the polynomial part is compatible with every
deletion, upon setting the corresponding even variables to zero. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
open Sullivan MvPolynomial
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

structure PolynomialProjection (I : Ideal (MvPolynomial {b : ι // Even (t b)} k)) where
  π (i : ℕ) : A.obj i →ₗ[k] (MvPolynomial {b : ι // Even (t b)} k)
  p1 : π 0 A.unit = 1
  pd (i : ℕ) (x : A.obj i) : π (i+1) (A.d i x) ∈ I
  pm (i j n : ℕ) (e : i+j=n) (x : A.obj i) (y : A.obj j) :
    π n (A.mul i j n e x y) = π i x * π j y
  px (a : ι) (h : Even (t a)) : π (t a) (P.x a) = X ⟨a,h⟩
  po (a : ι) (h : Odd (t a)) : π (t a) (P.x a) = 0

def Removed (S : Set ι) (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) : Prop :=
  ∀ a ∉ S, ∀ h : Even (t a), X ⟨a,h⟩ ∈ J

namespace PolynomialProjection
variable {P} {I J : Ideal (MvPolynomial {b : ι // Even (t b)} k)} (p : P.PolynomialProjection I)

def modJ (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) (i : ℕ) : A.obj i →ₗ[k] ((MvPolynomial {b : ι // Even (t b)} k) ⧸ J) :=
  (Ideal.Quotient.mkₐ k J).toLinearMap.comp (p.π i)

lemma modJ_apply (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) (x : A.obj i) :
    p.modJ J i x = Ideal.Quotient.mk J (p.π i x) := rfl

lemma modJ_mul (e : i+j=l) (x : A.obj i) (y : A.obj j) :
    p.modJ J l (A.mul i j l e x y) = p.modJ J i x * p.modJ J j y := by
  rw [modJ_apply,modJ_apply,modJ_apply,p.pm,map_mul]

lemma modJ_r (h : Removed S J) (x : A.obj i) :
    p.modJ J i ((P.r S).map i x) = p.modJ J i x := by
  induction i,x using P.induction with
  | unit => rw [GradedHom.map_unit]
  | gen b =>
    by_cases hb : b ∈ S
    · rw [P.keep hb]
    rw [P.discard hb,map_zero,p.modJ_apply]
    symm
    rcases Nat.even_or_odd (t b) with he|ho
    · rw [p.px b he,Ideal.Quotient.eq_zero_iff_mem]
      exact h b hb he
    rw [p.po b ho,map_zero]
  | zero i => rw [map_zero]
  | add i x y hx hy => simp only [map_add,hx,hy]
  | smul i c x hx => simp only [map_smul,hx]
  | mul i j l e x y hx hy => rw [GradedHom.map_mul,p.modJ_mul,p.modJ_mul,hx,hy]

def read (S : Set ι) (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) : ∀ m : ℤ, P.piece S m →ₗ[k] ((MvPolynomial {b : ι // Even (t b)} k) ⧸ J)
  | .ofNat i => (p.modJ J i).comp (P.part S i).subtype
  | .negSucc _ => 0

lemma boundary (ij : I ≤ J) (h : Removed S J) (m : ℤ) (x : P.piece S m) :
    p.read S J (m+1) (P.δ S m x) = 0 := by
  cases m with
  | negSucc i => rw [(P.negative S _ (by omega)).elim x 0,map_zero,map_zero]
  | ofNat i =>
    change p.modJ J (i+1) ((P.r S).map (i+1) (A.d i x.val)) = 0
    erw [p.modJ_r h,p.modJ_apply,Ideal.Quotient.eq_zero_iff_mem]
    exact ij (p.pd i x.val)

lemma read_mul (ha : a ∈ S) (he : Even (t a)) (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) (m : ℤ) (x : P.piece S m) :
    p.read S J (m+(t a:ℤ)) (P.mult ha (Set.Subset.refl S) m x) =
      Ideal.Quotient.mk J (X ⟨a,he⟩) * p.read S J m x := by
  cases m with
  | negSucc i =>
    rw [(P.negative S _ (by omega)).elim x 0,map_zero,map_zero,map_zero,mul_zero]
  | ofNat i =>
    change p.modJ J (i+t a) (A.mul (t a) i (i+t a) (by omega) (P.x a) x.val) =
      _ * p.modJ J i x.val
    erw [p.modJ_mul,p.modJ_apply,p.px a he]

variable [CharZero k]

def polynomialPart (hm : A.MinimalDifferential) (hs : After t S)
    (ha : a ∈ S) (hmin : ∀ b ∈ S, t a ≤ t b) (he : Even (t a))
    (ij : I ≤ J) (h : Removed S J) :
    PolynomialPart (P.evenStep hm hs ha hmin he) J ⟨a,he⟩ where
  proj := p.read S J
  boundary m n e x := by subst n; exact p.boundary ij h m x
  unit := ⟨A.unit,P.mem.mpr (P.r S).map_unit⟩
  closed := Subtype.ext (show (P.r S).map 1 (A.d 0 A.unit) = 0 by rw [A.closed,map_zero])
  one := show Ideal.Quotient.mk J (p.π 0 A.unit) = 1 by rw [p.p1,map_one]
  variable_mul m n e x := by subst n; exact p.read_mul ha he J m x

end PolynomialProjection
end Monodromy.PL.DGA.Presentation
