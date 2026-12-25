module

public import ArbitraryMonodromy.IntrinsicRows

@[expose] public section

/-! E₂ and the associated graded of the abutment, expressed using
only the local system of ordinary cohomology groups of the fibres. -/

noncomputable section
namespace Monodromy.Singular.Fib.DiskLifting
open LocalSystems CategoryTheory CategoryTheory.Category Pages
universe u
variable {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    {π : C(E,B)} (h : DiskLifting π) (k : Type u) [Field k]

/-- At x the coefficient module is Lₓ ⊗ Hⁿ(π⁻¹(x), k). Both factors
are transported along paths. -/
abbrev tensorRow (L : System k B) (n : ℕ) :=
  Coefficients.tensor L ((h.serre.condition k).row n)

structure SecondPage where
  iso : ∀ (L : System k B) (a : ℤ) (n : ℕ),
    term (sequence k π).obj 0 L a n ≅ ((cohomology k B).H a).obj (h.tensorRow k L n)
  natural : ∀ {L L' : System k B} (f : L ⟶ L') (a : ℤ) (n : ℕ),
    atPage (E := (sequence k π).obj) ((sequence k π).map f) 0 a n ≫ (iso L' a n).hom =
      (iso L a n).hom ≫ ((cohomology k B).H a).map
        (Coefficients.change f ((h.serre.condition k).row n))

/-- The three conclusions use the same filtered cochain complex.
The edge statement for scalar coefficients uses restriction to the
fibre over b and the genuine action of loops on its cohomology. -/
structure Conclusion (b : B) : Prop where
  second : Nonempty (h.SecondPage k)
  collapse : Collapse (sequence k π).obj
  edge : ∀ (n : ℕ) (x : H k (fibre π b) n),
    x ∈ LinearMap.range (mapH k (Vertical.inc π b) n) ↔
      ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b,
        (h.serre.condition k).move g n x = x

variable {h k} {b : B}

/-- Compose E₂ with the stable page and the isomorphism of that page
with the filtered quotient of the cohomology of E. -/
def Conclusion.graded (c : h.Conclusion k b) (L : System k B) (a : ℤ) (n : ℕ) :
    ((cohomology k B).H a).obj (h.tensorRow k L n) ≃ₗ[k]
      (abutment k π L (a+n)).Gr a :=
  (c.second.some.iso L a n).toLinearEquiv.symm.trans
    (Filtered.Abutment.graded_of_collapse (i := (a,n)) (H := complex k π) (j := L)
      (abutment k π L (a+n)) (bounded k π L) c.collapse)

variable [PathConnectedSpace B] (h b) {A : Type u} [CommRing A] [Algebra k A]
    (M : Model k (fibre π b) A)

def intrinsicSecond [FiniteDimensional k A] : h.SecondPage k where
  iso L a n := (h.secondPage b M).iso L a n ≪≫ ((cohomology k B).H a).mapIso
    (((M.extend π (h.serre.condition k) b).intrinsic (h.serre.condition k) L n).symm)
  natural := by
    intro L L' f a n
    let V := M.extend π (h.serre.condition k) b
    let R := h.serre.condition k
    let I : Comparison π (V.toFibre R) := h.secondPage b M
    have e : (V.toFibre R).rowMap f n ≫ (V.intrinsic R L' n).inv =
        (V.intrinsic R L n).inv ≫ Coefficients.change f (R.row n) := by
      rw [Iso.comp_inv_eq,assoc,V.intrinsic_natural,Iso.inv_hom_id_assoc]
    change _ ≫ ((I.iso L' a n).hom ≫ ((cohomology k B).H a).map (V.intrinsic R L' n).inv) =
      ((I.iso L a n).hom ≫ ((cohomology k B).H a).map (V.intrinsic R L n).inv) ≫ _
    rw [← assoc,I.natural,assoc,assoc,← Functor.map_comp,← Functor.map_comp,e]

theorem conclusion (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥)
    (field : FieldRange k A) : h.Conclusion k b := by
  let : FiniteDimensional k A := ci.finite
  exact ⟨⟨h.intrinsicSecond b M⟩,h.serre.degenerates b M ci even field,
    h.scalar_invariant_cycles b M ci even field⟩

end Monodromy.Singular.Fib.DiskLifting
