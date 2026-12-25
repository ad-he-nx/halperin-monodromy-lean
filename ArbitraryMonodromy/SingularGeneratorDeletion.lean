module

public import ArbitraryMonodromy.SingularGeneratorDelete
public import ArbitraryMonodromy.SingularGeneratorTransfer

@[expose] public section

/-! A finite free minimal differential graded algebra supplies the
deletion tower on every isomorphic polynomial–exterior complex. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
open Sullivan MvPolynomial
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ}
    (P : A.Presentation t) (hm : A.MinimalDifferential)

section
variable (D : Sullivan.Complex.{0,0} k) (E : ∀ i : ℕ, D.obj i ≃ₗ[k] A.obj i)
    (Ed : ∀ (i : ℕ) (x : D.obj i),
      E (i+1) (D.d i (i+1:ℕ) rfl x) = A.d i (E i x))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (D.obj i))

def toPiece : ∀ i : ℤ, D.obj i →ₗ[k] P.piece Set.univ i
  | .ofNat i => (E i).toLinearMap.codRestrict (P.part Set.univ i)
      (fun _ => P.mem.mpr (P.r_all _))
  | .negSucc _ => 0

include neg in
lemma toPiece_bij (i : ℤ) : Function.Bijective (P.toPiece D E i) := by
  cases i with
  | negSucc i =>
    exact ⟨fun x y _ => (neg _ (by omega)).elim x y,
      fun y => ⟨0,(P.negative Set.univ _ (by omega)).elim _ y⟩⟩
  | ofNat i =>
    exact ⟨fun _ _ h => (E i).injective (congrArg Subtype.val h),
      fun y => ⟨(E i).symm y.val,Subtype.ext ((E i).apply_symm_apply y.val)⟩⟩

def iso : D.Iso (P.complex hm Set.univ (after_all t)) where
  map i := LinearEquiv.ofBijective _ (P.toPiece_bij D E neg i)
  chain m n e x := by
    subst n
    cases m with
    | ofNat i =>
      apply Subtype.ext
      change E (i+1) (D.d i (i+1:ℕ) _ x) = (P.r Set.univ).map (i+1) (A.d i (E i x))
      rw [P.r_all]
      exact Ed i x
    | negSucc i =>
      rw [(neg _ (by omega)).elim x 0,map_zero,map_zero,map_zero,map_zero]

end

include hm in
theorem deletion [Finite ι] [CharZero k]
    (I : Ideal (MvPolynomial {b : ι // Even (t b)} k))
    (π : ∀ i : ℕ, A.obj i →ₗ[k] MvPolynomial {b : ι // Even (t b)} k)
    (p1 : π 0 A.unit = 1)
    (pd : ∀ (i : ℕ) (x : A.obj i), π (i+1) (A.d i x) ∈ I)
    (pm : ∀ (i j n : ℕ) (e : i+j=n) (x : A.obj i) (y : A.obj j),
      π n (A.mul i j n e x y) = π i x * π j y)
    (px : ∀ (a : ι) (h : Even (t a)), π (t a) (P.x a) = X ⟨a,h⟩)
    (po : ∀ a, Odd (t a) → π (t a) (P.x a) = 0)
    (D : Sullivan.Complex.{0,0} k) (E : ∀ i : ℕ, D.obj i ≃ₗ[k] A.obj i)
    (Ed : ∀ (i : ℕ) (x : D.obj i),
      E (i+1) (D.d i (i+1:ℕ) rfl x) = A.d i (E i x))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (D.obj i)) :
    Deletion D I :=
  (P.iso hm D E Ed neg).deletion (delete_all (P := P) ⟨π,p1,pd,pm,px,po⟩ hm)

end Monodromy.PL.DGA.Presentation
