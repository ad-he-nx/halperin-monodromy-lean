module

public import ArbitraryMonodromy.DescendAverageRow
public import ArbitraryMonodromy.DescendSections

@[expose] public section

/-! First nonzero transgression in characteristic zero for spaces
with finite fundamental group and homotopic left and right translations. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open BasedPath CategoryTheory Fib Fib.SerreLifting LocalSystems Filtered
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}
    [PathConnectedSpace X]

def constantSections (b : X) (V : ModuleCat k) : (base k X).Group 0 (constant X V) ≃ₗ[k] V :=
  (sectionsEquiv _).symm.trans (LinearEquiv.ofBijective
    (show sections (constant X V) →ₗ[k] V from
      ⟨⟨fun z => z.val ⟨b⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩) (by
      constructor
      · intro x y he
        exact Subtype.ext (funext fun z => (x.property (LocalSystems.path b z).hom).symm.trans
          (he.trans (y.property (LocalSystems.path b z).hom)))
      · exact fun a => ⟨⟨fun _ => a,fun _ => rfl⟩,rfl⟩))

lemma missing (van : ∀ i : ℕ, i < n → Subsingleton (H k (K b) (i+1)))
    (r p q : ℤ) (hr : 1 ≤ r) (hq : 0 < q) (hl : q ≤ n) :
    Subsingleton ((T k (endpoint b)).E r (p,q)) := by
  by_cases hp : p < 0
  · exact outside (endpoint b) k _ _ _ (.inl hp)
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, q = ↑(i+1) := ⟨(q-1).toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, p = ↑j := ⟨p.toNat,by omega⟩
  have := vanish (van i (by omega))
  have := (back k b (i+1)).injective.subsingleton
  exact advance_zero (RelativeRead.read_inj (disk b).serre b k j (i+1)).subsingleton hr

def finiteStep [Finite (FundamentalGroup X b)] [CharZero k] (hc : Central b)
    (van : ∀ i : ℕ, i < n → Subsingleton (H k (K b) (i+1))) :
    H k (K b) (n+1) ≃ₗ[k] H k X (n+2) := by
  letI := Fintype.ofFinite (FundamentalGroup X b)
  have := BasedPath.contractible b
  let e : H k (K b) 0 ≃ₗ[k] k :=
    (LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (oneH k (K b)))
      ⟨Contractible.one_injective (Classical.arbitrary (K b)),degree_zero⟩).symm
  let V := ModuleCat.of k (H k (K b) (n+1))
  let a := portion (V := V) (n := n+1) hc (LinearEquiv.refl k _)
  let d := portion (V := ModuleCat.of k k) hc e
  exact (constantSections b V).symm.trans ((a.range 0).symm.trans
    ((transferImage (projection k b) (missing van)).trans (d.range (n+2))))

end Monodromy.Singular.LoopOps
