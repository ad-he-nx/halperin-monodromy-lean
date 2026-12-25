module

public import ArbitraryMonodromy.PageTransport
public import ArbitraryMonodromy.ColumnRules

@[expose] public section

/-! E₂ identifications, natural for maps of local coefficients. After a
sequence of zero differentials we transport these maps along the actual
page isomorphisms. No identifications at later pages are inputs. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct Pages
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}

/-- An identification of each E₂ term with the corresponding direct
summand of Hᵃ(B, M ⊗ A). Coefficient maps are morphisms of spectral
sequences. The class map is the canonical map out of invariants. -/
structure SecondPage (p : Projectors P) (E : Family.{u,_,w} k (Rep.{u} k G)) where
  H : Cohomology.{u,v,w} k G
  additive : ∀ a, (H a).Additive
  cl : ∀ {M : Rep.{u} k G}, Fixed M → (H 0).obj M
  cl_map : ∀ {M N} (f : M ⟶ N) x, cl (Fixed.map f x) = ((H 0).map f).hom (cl x)
  enter : ∀ M a i, term E 0 M a i →ₗ[k] Col P H a M
  read : ∀ M a i, Col P H a M →ₗ[k] term E 0 M a i
  read_enter : ∀ M a i x, read M a i (enter M a i x) = x
  enter_read : ∀ M a i x, enter M a i (read M a i x) = ((H a).map (out p M i)).hom x
  coeff : ∀ {M N}, (M ⟶ N) → (E M ⟶ E N)
  coeff_enter : ∀ {M N} (f : M ⟶ N) a i x,
    enter N a i ((atPage (E := E) (coeff f) 0 a i).hom x) =
      ((H a).map (change P f)).hom (enter M a i x)

namespace SecondPage
variable (B : SecondPage p E)

def encode (h : Previous E n) (M : Rep.{u} k G) (a i : ℤ) :
    term E n M a i →ₗ[k] Col P B.H a M :=
  (B.enter M a i).comp (back E M a i n h).hom.hom

def decode (h : Previous E n) (M : Rep.{u} k G) (a i : ℤ) :
    Col P B.H a M →ₗ[k] term E n M a i :=
  (back E M a i n h).inv.hom.comp (B.read M a i)

lemma decode_encode (h : Previous E n) (M : Rep.{u} k G) (a i : ℤ) (x) :
    B.decode h M a i (B.encode h M a i x) = x := by
  rw [decode, encode, LinearMap.comp_apply, LinearMap.comp_apply, B.read_enter,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id]
  rfl

lemma encode_decode (h : Previous E n) (M : Rep.{u} k G) (a i : ℤ) (x) :
    B.encode h M a i (B.decode h M a i x) = ((B.H a).map (out p M i)).hom x := by
  have he (y) : (back E M a i n h).hom.hom ((back E M a i n h).inv.hom y) = y := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
    rfl
  simp only [encode, decode, LinearMap.comp_apply, he, B.enter_read]

lemma inj (h : Previous E n) (M : Rep.{u} k G) (a i : ℤ) :
    Function.Injective (B.encode h M a i) :=
  Function.LeftInverse.injective (B.decode_encode h M a i)

lemma natural (h : Previous E n) {M N : Rep.{u} k G} (f : M ⟶ N) (a i : ℤ) (x) :
    B.encode h N a i ((atPage (E := E) (B.coeff f) n a i).hom x) =
      ((B.H a).map (change P f)).hom (B.encode h M a i x) := by
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (back_natural h (B.coeff f) a i)) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [encode, LinearMap.comp_apply, e, B.coeff_enter]
  rfl

include B in
lemma even_rows (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥) :
    EvenRows E := by
  intro M a i hi
  have zero : P.grade i = ⊥ := hi.elim (H.below_zero i) (even i)
  have := B.additive a
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : term E 0 M a i) : B.enter M a i x = 0 := by
    have e := B.enter_read M a i (B.enter M a i x)
    rw [B.read_enter, out_empty p _ _ zero, (B.H a).map_zero] at e
    exact e
  exact ⟨fun x y => (Function.LeftInverse.injective (B.read_enter M a i)) ((hz x).trans (hz y).symm)⟩

end SecondPage
end Monodromy.Coefficients
