module

public import ArbitraryMonodromy.DescendTransgression

@[expose] public section

/-! A transgression isomorphism restricts to the images of every
endomorphism of the filtered complex. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k} (P : Hom A A)
    {r t : ℤ} {i j l : Index}

def rangeIso (e : A.E r i ≃ₗ[k] A.E t j)
    (comm : ∀ x, e (P.onE r i x) = P.onE t j (e x)) :
    LinearMap.range (P.onE r i) ≃ₗ[k] LinearMap.range (P.onE t j) :=
  LinearEquiv.ofBijective ((e.toLinearMap.domRestrict _).codRestrict _ (by
    rintro ⟨_,x,rfl⟩
    exact ⟨e x,(comm x).symm⟩)) (by
      constructor
      · intro x y he
        exact Subtype.ext (e.injective (congrArg Subtype.val he))
      · rintro ⟨_,y,rfl⟩
        obtain ⟨x,rfl⟩ := e.surjective y
        exact ⟨⟨_,x,rfl⟩,Subtype.ext (comm x)⟩)

def prevImage (h : Rel r i j) (g : Rel r j l)
    (hi : Subsingleton (A.E r i)) (hl : Subsingleton (A.E r l)) :
    LinearMap.range (P.onE (r+1) j) ≃ₗ[k] LinearMap.range (P.onE r j) :=
  rangeIso P (prevEquiv h g hi hl) (by
    intro x
    obtain ⟨x,rfl⟩ := repr x
    rfl)

def imageRange (p q : ℤ) (n : ℕ)
    (hi : ∀ r : ℤ, 2 ≤ r → r < n+2 → Subsingleton (A.E r (p-r,q-(1-r))))
    (hl : ∀ r : ℤ, 2 ≤ r → r < n+2 → Subsingleton (A.E r (p+r,q+(1-r)))) :
    LinearMap.range (P.onE (n+2) (p,q)) ≃ₗ[k] LinearMap.range (P.onE 2 (p,q)) := by
  induction n with
  | zero => rw [show (↑(0:ℕ)+2:ℤ) = 2 from rfl]
  | succ n ih =>
    rw [show (↑(n+1)+2:ℤ) = n+2+1 by omega]
    exact (prevImage P (sumIndex (by omega) (by omega)) rfl (hi (n+2) (by omega) (by omega))
      (hl (n+2) (by omega) (by omega))).trans
      (ih (fun r hr ht => hi r hr (by omega)) (fun r hr ht => hl r hr (by omega)))

end Monodromy.Filtered

namespace Monodromy.Singular.Fib.SerreLifting
open Filtered
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] {π : C(Y,X)} (P : Filtered.Hom (T k π) (T k π)) {n : ℕ}

def transferImage (van : ∀ r p q : ℤ, 1 ≤ r → 0 < q → q ≤ n → Subsingleton ((T k π).E r (p,q))) :
    LinearMap.range (P.onE 2 (0,↑(n+1))) ≃ₗ[k] LinearMap.range (P.onE 2 (↑(n+2),0)) := by
  rw [show (↑(n+1):ℤ) = n+1 by omega,show (↑(n+2):ℤ) = n+2 by omega]
  let e := LinearEquiv.ofBijective _ (transgression_bijective k π n)
  have he : ∀ x, e (P.onE _ _ x) = P.onE _ _ (e x) := P.onE_comm _ _ _ (direction n)
  exact (imageRange P 0 (n+1) n (fun r hr _ => outside π k _ _ _ (.inl (by omega)))
    (fun r hr ht => van _ _ _ (by omega) (by omega) (by omega))).symm.trans
    ((rangeIso P e he).trans (imageRange P (n+2) 0 n
      (fun r hr ht => van _ _ _ (by omega) (by omega) (by omega))
      (fun r hr _ => outside π k _ _ _ (.inr (by omega)))))

end Monodromy.Singular.Fib.SerreLifting
