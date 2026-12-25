module

public import ArbitraryMonodromy.SullivanStructure
public import ArbitraryMonodromy.DescendDGACup

@[expose] public section

/-! Transporting perturbation cohomology through a comparison of
cochain spaces in nonnegative degrees. Negative columns vanish by
the positive weight hypotheses, so degree zero is also preserved. -/

noncomputable section
namespace Monodromy.Pure.Perturbation
open MvPolynomial Module PL
variable {ι : Type} {A : DGA ℚ}
local notation "S" => MvPolynomial ι ℚ
variable {F : List (MvPolynomial ι ℚ × ℤ)} {w : ι → ℤ}
variable (P : Perturbation w F)
    (E : ∀ i : ℕ, columns w F i ≃ₗ[ℚ] A.obj i)
    (ED : ∀ (i : ℕ) (x : columns w F i),
      E (i+1) (P.δ (show (i:ℤ)+1 = ((i+1:ℕ):ℤ) by omega) x) = A.d i (E i x))

lemma δ_eq_zero {m n : ℤ} (e : m+1=n) (x : columns w F m) :
    P.δ e x = 0 ↔ P.D m x = 0 := by
  subst n
  rfl

lemma toH_zero_δ {m n : ℤ} (e : m+1=n) (x : LinearMap.ker (P.D n)) :
    P.toH n x = 0 ↔ ∃ y, P.δ e y = x.val := by
  obtain rfl : m = n-1 := by omega
  exact P.toH_zero x

include ED in
lemma dga_closed (i : ℕ) (x : columns w F i) :
    A.d i (E i x) = 0 ↔ P.D i x = 0 := by
  rw [← ED,map_eq_zero_iff _ (E (i+1)).injective,P.δ_eq_zero]

def dgaCycles (i : ℕ) : LinearMap.ker (P.D i) ≃ₗ[ℚ] A.Z i :=
  LinearEquiv.ofBijective
    (((E i).toLinearMap.comp (LinearMap.ker (P.D i)).subtype).codRestrict _
      (fun x => (P.dga_closed E ED i _).mpr x.property))
    ⟨fun _ _ h => Subtype.ext ((E i).injective (congrArg Subtype.val h)),by
      intro z
      obtain ⟨x,hx⟩ := (E i).surjective z.val
      exact ⟨⟨x,(P.dga_closed E ED i x).mp (by rw [hx,A.closed_of_mem])⟩,Subtype.ext hx⟩⟩

lemma dgaCycles_val (i : ℕ) (x : LinearMap.ker (P.D i)) :
    (P.dgaCycles E ED i x).val = E i x.val := rfl

variable (H : Weights w F)
include H in
lemma dga_exact (i : ℕ) (x : LinearMap.ker (P.D i)) :
    A.toH i (P.dgaCycles E ED i x) = 0 ↔ P.toH i x = 0 := by
  cases i with
  | zero =>
    rw [map_eq_zero_iff _ A.zero_injective,map_eq_zero_iff _ (P.dgaCycles E ED 0).injective]
    constructor
    · rintro rfl
      exact map_zero _
    intro hx
    obtain ⟨y,hy⟩ := (P.toH_zero x).mp hx
    rw [columns_negative H (by omega) y,map_zero] at hy
    exact Subtype.ext hy.symm
  | succ i =>
    rw [A.zero_iff,P.dgaCycles_val,
      P.toH_zero_δ (show (i:ℤ)+1 = ((i+1:ℕ):ℤ) by omega)]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨y,rfl⟩ := (E i).surjective z
      exact ⟨y,(E (i+1)).injective ((ED i y).trans hz)⟩
    · rintro ⟨y,hy⟩
      exact ⟨E i y,(ED i y).symm.trans (congrArg (E (i+1)) hy)⟩

def toDGA (i : ℕ) : P.Group i →ₗ[ℚ] A.H i :=
  (P.incomingSpace i).liftQ
    ((A.toH i).comp (P.dgaCycles E ED i).toLinearMap)
    (fun x hx => (P.dga_exact E ED H i x).mpr ((P.toH_zero x).mpr (P.mem_incomingSpace.mp hx)))

lemma toDGA_toH (i : ℕ) (x : LinearMap.ker (P.D i)) :
    P.toDGA E ED H i (P.toH i x) = A.toH i (P.dgaCycles E ED i x) := rfl

def dgaEquiv (i : ℕ) : P.Group i ≃ₗ[ℚ] A.H i :=
  LinearEquiv.ofBijective (P.toDGA E ED H i) ⟨by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z,rfl⟩ := P.onto _ x
    exact (P.dga_exact E ED H i z).mp hx,by
    intro x
    obtain ⟨z,rfl⟩ := A.onto i x
    obtain ⟨y,rfl⟩ := (P.dgaCycles E ED i).surjective z
    exact ⟨P.toH i y,rfl⟩⟩

lemma dgaEquiv_symm (i : ℕ) (z : A.Z i) :
    (P.dgaEquiv E ED H i).symm (A.toH i z) =
      P.toH i ((P.dgaCycles E ED i).symm z) := by
  apply (P.dgaEquiv E ED H i).injective
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (A.toH i) ((P.dgaCycles E ED i).apply_symm_apply z).symm

end Monodromy.Pure.Perturbation
