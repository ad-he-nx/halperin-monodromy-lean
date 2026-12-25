module

public import ArbitraryMonodromy.FilteredMVConnect
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! The unreduced suspension, its two open cones, and suspension of maps. -/

noncomputable section
namespace Monodromy.Singular.Suspension
open Topology Set
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]

def relation (X : Type) : Setoid (I × X) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = q.2)
  iseqv := {
    refl p := ⟨rfl,.inr (.inr rfl)⟩
    symm := by rintro x y ⟨h,a⟩; rw [← h]; tauto
    trans := by
      rintro x y z ⟨h,a⟩ ⟨g,b⟩
      rw [← h] at b
      exact ⟨h.trans g,by rcases a with h|h|h <;> first | tauto | rw [h]; exact b⟩
  }

abbrev Space (X : Type) [TopologicalSpace X] := Quotient (relation X)
def q : I × X → Space X := Quotient.mk _
lemma quotient : IsQuotientMap (q (X := X)) := isQuotientMap_quotient_mk'
lemma eq {p r : I × X} : q p = q r ↔ p.1 = r.1 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = r.2) :=
  Quotient.eq

def height : Space X → I := Quotient.lift Prod.fst (fun _ _ h => h.1)
lemma height_q (p : I × X) : height (q p) = p.1 := rfl
lemma continuous_height : Continuous (height (X := X)) :=
  quotient.continuous_iff.mpr continuous_fst

def U (X : Type) [TopologicalSpace X] : Set (Space X) := {x | height x ≠ 1}
def V (X : Type) [TopologicalSpace X] : Set (Space X) := {x | height x ≠ 0}
lemma openU : IsOpen (U X) := isOpen_ne_fun continuous_height continuous_const
lemma openV : IsOpen (V X) := isOpen_ne_fun continuous_height continuous_const
lemma cover : U X ∪ V X = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : height x = 1
  · exact .inr (h.symm ▸ one_ne_zero : height x ≠ 0)
  · exact .inl h

lemma connected [PathConnectedSpace X] : PathConnectedSpace (Space X) :=
  by
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0,by simp⟩)
    exact quotient.surjective.pathConnectedSpace quotient.continuous

def map (f : C(X,X)) : C(Space X,Space X) where
  toFun := Quotient.lift (fun p => q (p.1,f p.2)) (by
    intro p r h
    apply eq.mpr
    exact ⟨h.1,h.2.imp_right fun h => h.imp_right (congrArg f)⟩)
  continuous_toFun := quotient.continuous_iff.mpr
    (quotient.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

lemma map_q (f : C(X,X)) (p : I × X) : map f (q p) = q (p.1,f p.2) := rfl
lemma map_height (f : C(X,X)) (a : Space X) : height (map f a) = height a := by
  obtain ⟨p,rfl⟩ := quotient.surjective a
  rfl
lemma mapU (f : C(X,X)) : MapsTo (map f) (U X) (U X) :=
  fun a h => (map_height f a).trans_ne h
lemma mapV (f : C(X,X)) : MapsTo (map f) (V X) (V X) :=
  fun a h => (map_height f a).trans_ne h

variable (S : Set (Space X))
abbrev above := q ⁻¹' S
abbrev withinSet := S.restrictPreimage q

lemma restriction (hs : IsOpen S) : IsQuotientMap (withinSet S) :=
  quotient.restrictPreimage_isOpen hs

noncomputable def rep (a : Space X) : I × X := quotient.surjective a |>.choose
lemma rep_q (a : Space X) : q (rep a) = a := (quotient.surjective a).choose_spec
lemma rep_height (a : Space X) : (rep a).1 = height a := by
  exact congrArg height (rep_q a)

end Monodromy.Singular.Suspension

