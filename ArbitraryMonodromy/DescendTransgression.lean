module

public import ArbitraryMonodromy.DescendScalarBottom
public import ArbitraryMonodromy.DescendPrev

@[expose] public section

/-! The transgression is an isomorphism in the first possible positive
degree for a contractible total space and simply connected base. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X)

omit [SimplyConnectedSpace X] in
lemma outside (π : C(Y,X)) (k : Type u) [Field k] (r p q : ℤ)
    (out : p < 0 ∨ q < 0) : Subsingleton ((T k π).E r (p,q)) :=
  ModuleCat.isZero_iff_subsingleton.mp (quadrant π (Scalar.L k X) _ _ _ out)

include h in
lemma missing {n : ℕ} (van : ∀ i : ℕ, i < n → Subsingleton (H k (fibre π b) (i+1)))
    (r p q : ℤ) (hr : 1 ≤ r) (hq : 0 < q) (hl : q ≤ n) :
    Subsingleton ((T k π).E r (p,q)) := by
  by_cases hp : p < 0
  · exact outside π k _ _ _ (.inl hp)
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, q = ↑(i+1) := ⟨(q-1).toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, p = ↑j := ⟨p.toNat,by omega⟩
  have := van i (by omega)
  exact advance_zero (h.read_inj b k j (i+1)).subsingleton hr

variable {n : ℕ} (van : ∀ i : ℕ, i < n → Subsingleton (H k (fibre π b) (i+1)))

def upperPage (van : ∀ i : ℕ, i < n → Subsingleton (H k (fibre π b) (i+1))) :
    (T k π).E (n+2) (0,n+1) ≃ₗ[k] (T k π).E 2 (0,n+1) :=
  prevRange _ _ _ n (fun r hr _ => outside π k _ _ _ (.inl (by omega)))
    (fun r hr ht => h.missing b van _ _ _ (by omega) (by omega) (by omega))

def lowerPage (van : ∀ i : ℕ, i < n → Subsingleton (H k (fibre π b) (i+1))) :
    (T k π).E (n+2) (n+2,0) ≃ₗ[k] (T k π).E 2 (n+2,0) :=
  prevRange _ _ _ n (fun r hr ht => h.missing b van _ _ _ (by omega) (by omega) (by omega))
    (fun r hr _ => outside π k _ _ _ (.inr (by omega)))

lemma direction (n : ℕ) : Rel (n+2) (0,n+1) (n+2,0) := sumIndex (by omega) (by omega)

variable [ContractibleSpace Y]

omit [SimplyConnectedSpace X] in
lemma eventual (k : Type u) [Field k] (π : C(Y,X)) (r p q : ℤ)
    (hs : Stable r (p,q)) (hp : 0 < p+q) : Subsingleton ((T k π).E r (p,q)) := by
  have ht : Subsingleton (((data k Y).cochains.cohomology.H (p+q)).obj
      ((pullback π).obj (Scalar.L k X))) := by
    obtain ⟨j,e⟩ : ∃ j : ℕ, p+q = ↑(j+1) := ⟨(p+q-1).toNat,by omega⟩
    rw [e]
    exact (show Subsingleton (H k Y (j+1)) from
      ⟨fun x y => (Contractible.positive x).trans (Contractible.positive y).symm⟩)
  exact ((abutment k π (Scalar.L k X) (p+q)).convergence
    (bounded k π (Scalar.L k X)) hs).injective.subsingleton

omit [SimplyConnectedSpace X] in
lemma transgression_bijective (k : Type u) [Field k] (π : C(Y,X)) (n : ℕ) :
    Function.Bijective ((T k π).δ (direction n)) := by
  let r : ℤ := n+2
  have hz : Subsingleton ((T k π).E (r+1) (0,n+1)) :=
    eventual k π _ _ _ (by unfold Stable; dsimp [r];omega) (by omega)
  have hw : Subsingleton ((T k π).E (r+1) (n+2,0)) :=
    eventual k π _ _ _ (by unfold Stable; dsimp [r];omega) (by omega)
  have a : Rel r (-r,(n:ℤ)+r) (0,n+1) := sumIndex (by omega) (by omega)
  have d : Rel r (n+2,0) (n+2+r,1-r) := sumIndex rfl (by omega)
  have hin := outside π k r (-r) (n+r) (.inl (by unfold r; omega))
  have hout := outside π k r (n+2+r) (1-r) (.inr (by unfold r; omega))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := exact_of_next a (direction n) hz x hx
    rw [hin.elim y 0,map_zero]
  · exact fun x => exact_of_next (direction n) d hw x (hout.elim _ _)

end Monodromy.Singular.Fib.SerreLifting
