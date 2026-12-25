module

public import ArbitraryMonodromy.DescendPeriods

@[expose] public section

/-! A functional on the fundamental group gives a one-cocycle by
closing each edge with the chosen paths from the basepoint. Changing
the closing paths has no effect on the edge values around loops. -/

noncomputable section
namespace Monodromy.Singular.Scalar
open LocalSystems LocalSystems.SimplexData Convexity CategoryTheory
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {b : X}

abbrev Functional (k : Type u) [Field k] (b : X) := Additive (FundamentalGroup X b) →+ k

def edgeVal (φ : Functional k b) {a c : FundamentalGroupoid X} (f : a ⟶ c) :=
  φ (Additive.ofMul (loop b f))

lemma edgeVal_comp (φ : Functional k b) {a c d : FundamentalGroupoid X}
    (f : a ⟶ c) (g : c ⟶ d) :
    edgeVal φ (f ≫ g) = edgeVal φ g + edgeVal φ f := by
  rw [edgeVal,loop_comp]
  exact map_add φ _ _

lemma edgeVal_loop (φ : Functional k b) (g : FundamentalGroup X b) :
    edgeVal φ g.asHom = φ (Additive.ofMul g) := by
  let a : FundamentalGroup X b := .of (LocalSystems.path b ⟨b⟩).hom
  let c : FundamentalGroup X b := .of (LocalSystems.path b ⟨b⟩).inv
  let f := fun t => φ (Additive.ofMul t)
  have he (x y) : f (x*y) = f x + f y := map_add φ _ _
  have e : c * a = 1 := congrArg CategoryTheory.End.of (LocalSystems.path b ⟨b⟩).hom_inv_id
  have z : f c + f a = 0 := by rw [←he,e]; exact map_zero φ
  change f ((c*g)*a) = f g
  rw [he,he,add_comm (f c),add_assoc,z,add_zero]

def character (φ : Functional k b) (σ : Simplex X 1) :=
  edgeVal φ (edge σ (StdSimplex.single 0) (StdSimplex.single 1))

lemma character_face (φ : Functional k b) (σ : Simplex X 2) (i : ℕ) :
    character φ (σ.comp (tri i)) =
      edgeVal φ (edge σ (StdSimplex.single (omitAt 1 i 0))
        (StdSimplex.single (omitAt 1 i 1))) := by
  unfold character
  rw [edge_comp]
  simp only [tri,onDelta,ContinuousMap.coe_mk]
  exact congrArg₂ (fun p q => edgeVal φ (edge σ p q))
    (StdSimplex.map_single 0 (omitAt 1 i)) (StdSimplex.map_single 1 (omitAt 1 i))

lemma character_closed (φ : Functional k b) : d (character φ) = 0 := by
  funext σ
  have e := edgeVal_comp φ (edge σ (StdSimplex.single 0) (StdSimplex.single 1))
    (edge σ (StdSimplex.single 1) (StdSimplex.single 2))
  rw [edge_trans] at e
  simp only [d,ordinaryD_apply,Finset.sum_range_succ,Finset.sum_empty,Finset.range_zero,
    zero_add,pow_zero,pow_one,one_smul,neg_one_smul,show (1:ℕ)+1 = 2 from rfl,neg_one_sq]
  change character φ (σ.comp (tri 0)) + -character φ (σ.comp (tri 1)) +
    character φ (σ.comp (tri 2)) = 0
  rw [character_face,character_face,character_face]
  exact (show ∀ x y z : k, y = x + z → x + -y + z = 0 by rintro x _ z rfl; abel) _ _ _ e

def characterZ (b : X) : Functional k b →ₗ[k] Z k X 1 where
  toFun φ := ⟨character φ,character_closed φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma edgeVal_cast (φ : Functional k b) {x y x' y' : X} (p : Path x y) (hx : x' = x)
    (hy : y' = y) :
    edgeVal φ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.cast hx hy))) =
    edgeVal φ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) := by
  subst x' y'
  rfl

lemma eval_character (φ : Functional k b) (p : Path b b) :
    eval (characterZ b φ) (asSimplex p) =
      φ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  change character φ (asSimplex p) = _
  rw [character,edge_asSimplex,edgeVal_cast]
  exact edgeVal_loop φ _

theorem character_bijective (k : Type u) [Field k] (b : X) :
    Function.Bijective (cls.comp (characterZ (k := k) b)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro φ h
    apply AddMonoidHom.ext
    intro g
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.toPath
    have e := eval_loop_zero (characterZ b φ) h p
    rw [eval_character,hp] at e
    exact e
  · intro x
    obtain ⟨c,rfl⟩ := (D k X).onto _ (L k X) x
    refine ⟨periods b c,?_⟩
    change cls (characterZ b (periods b c)) = cls c
    rw [←sub_eq_zero,←map_sub]
    apply zero_on_loops b
    intro p
    change eval (characterZ b (periods b c)) (asSimplex p) - eval c (asSimplex p) = 0
    rw [eval_character]
    exact sub_self _

def degree_one (k : Type u) [Field k] (b : X) : H k X 1 ≃ₗ[k] Functional k b :=
  (LinearEquiv.ofBijective _ (character_bijective k b)).symm

end Monodromy.Singular.Scalar
