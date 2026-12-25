module

public import ArbitraryMonodromy.RationalHomotopyStep

@[expose] public section

/-! Homotopy classification of morphisms from a minimal algebra to forms on a sphere. -/

noncomputable section
namespace Monodromy.PL.Hopf
open DGA DGA.Minimal DGA.Pairing Singular.Sphere Module
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ}
    (f g : AlgebraMap X n)
local notation "C" => rationalForms X

def Homotopic (f g : AlgebraMap X n) : Prop :=
  ∃ H : (minimalForms X).Hom (pathAlgebra n),
    (∀ i x, (ev n 0).map i (H.map i x) = f.map i x) ∧
    (∀ i x, (ev n 1).map i (H.map i x) = g.map i x)

theorem homotopic_of_eq (eq : functional f = functional g) : Homotopic f g := by
  choose step hs using fun m (a : Partial f g m) => Hopf.next f g eq a
  let t : ∀ m, Partial f g m := Nat.rec (base f g) step
  have ht (n i) (x : (model C n).obj i) :
      (t (n+1)).g.map i ((edge C n).map i x) = (t n).g.map i x := hs n (t n) i x
  have hw {n m i} (e : n ≤ m) (x : (model C n).obj i) :
      (t m).g.map i ((between C e).map i x) = (t n).g.map i x := by
    induction m,e using Nat.le_induction with
    | base => rw [between_self]
    | succ m e ih => rw [between_step C e,ht,ih]
  let H : (limit C).Hom (pathAlgebra n) := {
    map := fun i => (t i).g.map i
    map_unit := (t 0).g.map_unit
    map_d := by
      intro i x
      change (t (i+1)).g.map (i+1) ((model C (i+1)).d i
        ((between C (Nat.le_succ i)).map i x)) = _
      erw [Hom.map_d,hw]
      rfl
    map_mul := by
      intro i j l e x y
      change (t l).g.map l ((model C l).mul i j l e
        ((between C (by omega : i ≤ l)).map i x) ((between C (by omega : j ≤ l)).map j y)) = _
      erw [Hom.map_mul,hw,hw]
      rfl }
  have he (i : ℕ) (x : (limit C).obj i) : (inclusion C i).map i x = x := by
    apply view_inj C (le_refl i)
    erw [view_inclusion C (le_refl i) (le_refl i)]
    rfl
  exact ⟨H,fun i x => ((t i).comm i x).trans (congrArg (f.map i) (he i x)),
    fun i x => ((t i).other i x).trans (congrArg (g.map i) (he i x))⟩

theorem homotopic_iff : Homotopic f g ↔ functional f = functional g := by
  refine ⟨?_,homotopic_of_eq f g⟩
  rintro ⟨H,h0,h1⟩
  apply LinearMap.ext
  intro v
  have h := low (cylinder (sphere_low n))
  rw [functional,functional,LinearMap.comp_apply,LinearMap.comp_apply,
    ←hopf_natural _ h _ H f (ev n 0) h0,←hopf_natural _ h _ H g (ev n 1) h1]
  unfold ev
  rw [endpoint_same]

def relation (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (n : ℕ) :
    Setoid (AlgebraMap X n) where
  r := Homotopic
  iseqv := ⟨fun _ => (homotopic_iff _ _).mpr rfl,
    fun h => (homotopic_iff _ _).mpr ((homotopic_iff _ _).mp h).symm,
    fun h k => (homotopic_iff _ _).mpr
      (((homotopic_iff _ _).mp h).trans ((homotopic_iff _ _).mp k))⟩

/-- Homotopy classes of algebraic maps to sphere forms correspond to
arbitrary functionals on indecomposables, even without finite type. -/
def classification (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (n : ℕ) :
    Quotient (relation X n) ≃ Dual ℚ ((minimalForms X).Q (n+2)) :=
  Equiv.ofBijective (Quotient.lift functional (fun _ _ h => (homotopic_iff _ _).mp h)) (by
    constructor
    · intro a b
      obtain ⟨a,rfl⟩ := Quotient.exists_rep a
      obtain ⟨b,rfl⟩ := Quotient.exists_rep b
      exact fun he => Quotient.sound ((homotopic_iff _ _).mpr he)
    · intro φ
      obtain ⟨a,rfl⟩ := algebraic_onto X n φ
      exact ⟨Quotient.mk _ a,rfl⟩)

theorem classifies (a : AlgebraMap X n) :
    classification X n (Quotient.mk _ a) = functional a := rfl

end Monodromy.PL.Hopf

