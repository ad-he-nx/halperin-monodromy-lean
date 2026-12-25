module

public import ArbitraryMonodromy.DescendTwoRows

@[expose] public section

/-! Advancing through pages on which both adjacent groups vanish.
The isomorphism to the earlier page is induced by inclusion of cycles. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k} {r : ℤ} {i j l : Index}

def retreat (h : Rel r i j) (hi : Subsingleton (A.E r i)) :
    A.E (r+1) j →ₗ[k] A.E r j :=
  (A.N (r+1) j).liftQ (A.forgetZ r j) (by
    intro x hx
    obtain ⟨z,hz⟩ := (lift_boundary h x).mpr hx
    rw [hi.elim z 0,map_zero] at hz
    exact hz.symm)

lemma retreat_cl (h : Rel r i j) (hi : Subsingleton (A.E r i)) (x : A.Z (r+1) j) :
    retreat h hi (A.cl (r+1) j x) = A.forgetZ r j x := rfl

lemma retreat_injective (h : Rel r i j) (hi : Subsingleton (A.E r i)) :
    Function.Injective (retreat h hi) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := repr z
  exact (cl_zero x).mpr ((lift_boundary h x).mp ⟨0,(map_zero _).trans hz.symm⟩)

lemma retreat_cycle (h : Rel r i j) (hi : Subsingleton (A.E r i))
    (g : Rel r j l) (x : A.E (r+1) j) : A.δ g (retreat h hi x) = 0 := by
  obtain ⟨x,rfl⟩ := repr x
  exact forgetZ_cycle g x

def prevEquiv (h : Rel r i j) (g : Rel r j l)
    (hi : Subsingleton (A.E r i)) (hl : Subsingleton (A.E r l)) :
    A.E (r+1) j ≃ₗ[k] A.E r j :=
  LinearEquiv.ofBijective _ ⟨retreat_injective h hi,fun y => by
    obtain ⟨z,hz⟩ := lift_cycle g y (hl.elim _ _)
    exact ⟨A.cl _ _ z,hz⟩⟩

lemma advance_zero {t : ℤ} (hz : Subsingleton (A.E t i)) (h : t ≤ r) :
    Subsingleton (A.E r i) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = t+n := ⟨(r-t).toNat,by omega⟩
  clear h
  induction n with
  | zero => rw [Nat.cast_zero,add_zero]; exact hz
  | succ n ih =>
    rw [show t+↑(n+1) = t+n+1 by omega]
    have van (x : A.E (t+n+1) i) : x = 0 := by
      obtain ⟨z,rfl⟩ := repr x
      exact (cl_zero z).mpr ((lift_boundary (prev_rel _ _) z).mp ⟨0,ih.elim _ _⟩)
    exact ⟨fun x y => (van x).trans (van y).symm⟩

def prevRange (A : Filtered.{u,v} k) (p q : ℤ) (n : ℕ)
    (hi : ∀ r : ℤ, 2 ≤ r → r < n+2 → Subsingleton (A.E r (p-r,q-(1-r))))
    (hl : ∀ r : ℤ, 2 ≤ r → r < n+2 → Subsingleton (A.E r (p+r,q+(1-r)))) :
    A.E (n+2) (p,q) ≃ₗ[k] A.E 2 (p,q) := by
  induction n with
  | zero =>
    rw [show (↑(0:ℕ)+2:ℤ) = 2 from rfl]
  | succ n ih =>
    rw [show (↑(n+1)+2:ℤ) = n+2+1 by omega]
    exact (prevEquiv (sumIndex (by omega) (by omega)) rfl (hi (n+2) (by omega) (by omega))
      (hl (n+2) (by omega) (by omega))).trans
      (ih (fun r hr ht => hi r hr (by omega)) (fun r hr ht => hl r hr (by omega)))

end Monodromy.Filtered
