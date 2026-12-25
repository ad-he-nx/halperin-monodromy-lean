module

public import ArbitraryMonodromy.FilteredConvergence
public import ArbitraryMonodromy.FilteredSerre

@[expose] public section

/-! The consequence on the abutment of simultaneous collapse. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable {A : Filtered.{u,v} k} {r n p : ℤ} {i : Index}
    {T : ModuleCat.{v} k}

open Pages

def stableIndex (i : Index) : ℕ := i.1.toNat + i.2.toNat

lemma stableIndex_spec (i : Index) : Stable (number (stableIndex i)) i := by
  unfold Stable number stableIndex
  omega

variable {J : Type*} (H : J → Filtered.{u,v} k)
abbrev family : Family.{u,_,v} k J := fun j => (H j).sequence 2

lemma previous (collapse : Collapse (family H)) (n : ℕ) : Previous (family H) n := by
  intro m _ j a b
  rw [Pages.d,collapse,ModuleCat.hom_zero]

variable {H} {j : J}

/-- Compose E₂ ≅ Eᵣ for a sufficiently large r with its identification
with the associated graded of the total cohomology. -/
def Abutment.graded_of_collapse (W : (H j).Abutment (total i) T)
    (h : (H j).Bounded) (collapse : Collapse (family H)) :
    (H j).E 2 i ≃ₗ[k] W.Gr i.1 :=
  (back (family H) j i.1 i.2 (stableIndex i) (previous H collapse _)).toLinearEquiv.symm.trans
    (W.convergence h (stableIndex_spec i))

open LocalSystems
universe w
variable {X : Type w} [TopologicalSpace X] [PathConnectedSpace X]
    {L : System k X ⥤ Filtered.{u,v} k} {A : FundamentalGroupoid X → Type u}
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] {F : Fibre k A}
    {C : Cohomology.{u,w,v} k X}

/-- Identification of the graded factors of total cohomology with the
base cohomology of the rows. No splitting of the filtration is asserted. -/
def graded (b : X) (W : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) (field : FieldRange k (A ⟨b⟩))
    (I : Formula F (sequences L) C) (P : Pairing L)
    (h₂ : Second I (F.graded b W) P) (M : System k X) (p q : ℤ)
    (h : (L.obj M).Bounded) (U : (L.obj M).Abutment (p+q) T) :
    (C.H p).obj (F.row M q) ≃ₗ[k] U.Gr p :=
  (I.iso M p q).toLinearEquiv.symm.trans
    (Abutment.graded_of_collapse (i := (p,q)) (H := L.obj) (j := M) U h
      (collapse b W even field I P h₂))

end Monodromy.Filtered
