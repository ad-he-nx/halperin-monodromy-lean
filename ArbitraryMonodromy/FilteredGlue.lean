module

public import ArbitraryMonodromy.FilteredMatch
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-! Gluing the base lift and its prescribed sides. The compact disjoint
union of the faces maps onto the boundary by a quotient map. No
separation assumption on the target of the lift is needed. -/

noncomputable section
namespace Monodromy.Singular.Fib.Slide
open Convexity Semi LocalSystems.SimplexData
open scoped unitInterval
universe w
variable {Y : Type w} [TopologicalSpace Y] {n i j : ℕ}

abbrev Pieces (n : ℕ) := Delta (n+1) ⊕ Fin (n+2) × Box n
abbrev Horn (n : ℕ) := {a : Box (n+1) // boundary a}

def assemble (n : ℕ) : Pieces n → Horn n
  | .inl x => ⟨(0,x),Or.inl rfl⟩
  | .inr (i,t,x) => ⟨(t,δ n i.val x),on_side _ (by omega) _ _⟩

lemma assemble_continuous (n : ℕ) : Continuous (assemble n) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact (continuous_const.prodMk continuous_id).subtype_mk _
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (continuous_fst.prodMk ((δ n i.val).continuous.comp continuous_snd)).subtype_mk _

lemma assemble_surj (n : ℕ) : Function.Surjective (assemble n) := by
  rintro ⟨⟨t,x⟩,ha⟩
  rcases boundary_cases _ ha with e|⟨i,hi,y,e⟩
  · exact ⟨.inl x,Subtype.ext (Prod.ext e.symm rfl)⟩
  · exact ⟨.inr (⟨i,by omega⟩,t,y),Subtype.ext (Prod.ext rfl e.symm)⟩

def values (f : Simplex Y (n+1)) (B : ℕ → C(I × Delta n,Y)) : Pieces n → Y
  | .inl x => f x
  | .inr (i,t,x) => B i.val (t,x)

lemma values_continuous (f : Simplex Y (n+1)) (B : ℕ → C(I × Delta n,Y)) :
    Continuous (values f B) :=
  continuous_sum_dom.mpr ⟨f.continuous,
    continuous_prod_of_discrete_left.mpr fun i => (B i.val).continuous⟩

lemma values_compatible (f : Simplex Y (n+1)) (B : ℕ → C(I × Delta n,Y))
    (hb : ∀ i ≤ n+1, ∀ x, B i (0,x) = f (δ n i x)) (h : Matching n B)
    (a b : Pieces n) (e : assemble n a = assemble n b) :
    values f B a = values f B b := by
  rcases a with x|⟨i,t,x⟩ <;> rcases b with y|⟨j,u,y⟩
  · exact congrArg f (congrArg Prod.snd (congrArg Subtype.val e))
  · have eu : 0 = u := congrArg Prod.fst (congrArg Subtype.val e)
    have ex : x = δ n j.val y := congrArg Prod.snd (congrArg Subtype.val e)
    subst u x
    exact (hb j.val (by omega) y).symm
  · have et : t = 0 := congrArg Prod.fst (congrArg Subtype.val e)
    have ey : δ n i.val x = y := congrArg Prod.snd (congrArg Subtype.val e)
    subst t y
    exact hb i.val (by omega) x
  · have et : t = u := congrArg Prod.fst (congrArg Subtype.val e)
    have eq : δ n i.val x = δ n j.val y := congrArg Prod.snd (congrArg Subtype.val e)
    subst u
    exact match_sides h (by omega) (by omega) t x y eq

theorem glue {n : ℕ} (f : Simplex Y (n+1)) (B : ℕ → C(I × Delta n,Y))
    (hb : ∀ i ≤ n+1, ∀ x, B i (0,x) = f (δ n i x)) (h : Matching n B) :
    ∃ F : C({a : Box (n+1) // boundary a},Y),
      (∀ x (ha : boundary (0,x)), F ⟨(0,x),ha⟩ = f x) ∧
      (∀ i ≤ n+1, ∀ t x (ha : boundary (t,δ n i x)), F ⟨(t,δ n i x),ha⟩ = B i (t,x)) := by
  choose r hr using assemble_surj n
  let G := values f B ∘ r
  have he (a) : G (assemble n a) = values f B a := values_compatible f B hb h _ _ (hr _)
  have hc : Continuous G := by
    have : T2Space (Delta (n+1)) :=
      (StdSimplex.isEmbedding_toFun_comp_weights _ _).t2Space
    have q := Topology.IsQuotientMap.of_surjective_continuous
      (assemble_surj n) (assemble_continuous n)
    apply q.continuous_iff.mpr
    rw [show G ∘ assemble n = values f B from funext he]
    exact values_continuous f B
  exact ⟨⟨G,hc⟩,fun x _ => he (.inl x),fun i hi t x _ => he (.inr (⟨i,by omega⟩,t,x))⟩

end Monodromy.Singular.Fib.Slide
