module

public import ArbitraryMonodromy.DescendDeckAction
public import ArbitraryMonodromy.DescendScalarCup

@[expose] public section

/-! Degree-one classes have explicit primitives on labelled simplices.
The primitive of a character times a cocycle changes by the period
times that cocycle. This formula identifies the classes killed at
each step of descent. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems LocalSystems.SimplexData Fib.RelativeRead Convexity
variable {X : Type} [TopologicalSpace X] {b : X} {i j n : ℕ}

def products (X : Type) [TopologicalSpace X] (n : ℕ) :
    Submodule ℚ (Singular.H ℚ X (n+1)) :=
  Submodule.span ℚ {z | ∃ (x : Singular.H ℚ X 1) (y : Singular.H ℚ X n),
    Fib.scalarProduct (show 1+n=n+1 by omega) x y = z}

def potential (φ : Scalar.Functional ℚ b) : W b 0 :=
  fun s => φ (Additive.ofMul s.2)

variable [PathConnectedSpace X]

def product (e : i+j=n) : H b i →ₗ[ℚ] H b j →ₗ[ℚ] H b n :=
  (D b).natCup (scalarPair ℚ Unit) i j n e

lemma pull_product (b : X) (e : i+j=n) (x : Singular.H ℚ X i) (y : Singular.H ℚ X j) :
    pull b n (Fib.scalarProduct e x y) = product e (pull b i x) (pull b j y) := by
  obtain ⟨x,rfl⟩ := (Singular.D ℚ X).onto i (Scalar.L ℚ X) x
  obtain ⟨y,rfl⟩ := (Singular.D ℚ X).onto j (Scalar.L ℚ X) y
  rfl

lemma pull_cup (b : X) (x : Singular.H ℚ X i) (y : Singular.H ℚ X j) :
    pull b (i+j) (Singular.cupH x y) = cupH (pull b i x) (pull b j y) :=
  pull_product b rfl x y

lemma d_potential (φ : Scalar.Functional ℚ b) :
    d b 0 (potential φ) = copy b 1 (Scalar.character φ) := by
  funext ⟨s,g⟩
  rw [d_apply,copy_apply]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one,
    one_smul,neg_one_smul,zero_add,potential,face]
  have h : turn b s (omitAt 0 0) = loop b (edge s (StdSimplex.single 0)
      (StdSimplex.single 1)) := by
    have e : onDelta (omitAt 0 0) (first 0) = StdSimplex.single 1 :=
      StdSimplex.map_single 0 (omitAt 0 0)
    rw [turn,e]
    rfl
  rw [turn_last,one_mul,h]
  rw [show ∀ a : G b, φ (Additive.ofMul (a*g)) =
    φ (Additive.ofMul a) + φ (Additive.ofMul g) from fun _ => map_add φ _ _,add_neg_cancel_right]
  rfl

def timesCharacter (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n) : Scalar.Z ℚ X (n+1) :=
  (Singular.D ℚ X).cycleCup (scalarPair ℚ X) 1 n (n+1) (by omega) (Scalar.characterZ b φ) x

lemma timesCharacter_mem (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n) :
    Scalar.cls (timesCharacter φ x) ∈ products X n :=
  Submodule.subset_span ⟨Scalar.cls (Scalar.characterZ b φ),Scalar.cls x,rfl⟩

def primitive (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n) : W b n :=
  (data b).cup (scalarPair ℚ Unit) 0 n n (Nat.zero_add _) (potential φ) (copy b n x.val)

lemma d_primitive (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n) :
    d b n (primitive φ x) = copy b (n+1) (timesCharacter φ x).val := by
  have he := (data b).leibniz (scalarPair ℚ Unit) (Nat.zero_add n) (potential φ) (copy b n x.val)
  have hc : (data b).d n (Scalar.L ℚ Unit) (copy b n x.val) = 0 := (copyZ b n x).property
  have hp : (data b).d 0 (Scalar.L ℚ Unit) (potential φ) = copy b 1 (Scalar.character φ) :=
    d_potential φ
  rw [hc,map_zero,smul_zero,add_zero,hp] at he
  exact he

lemma primitive_apply (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n)
    (s : Simplex X n) (g : G b) :
    primitive φ x (s,g) = φ (Additive.ofMul g) * (show ℚ from x.val s) := by
  let e := Nat.zero_add n
  have h : back e = OrderHom.id := by ext i; rw [back_val,Nat.zero_add];rfl
  change φ (Additive.ofMul (turn b s (front e) * g)) * (show ℚ from x.val (s.comp (onDelta (back e)))) = _
  rw [turn_first b s _ (by rfl),one_mul,h,onDelta_id]
  rfl

lemma Δ_primitive (φ : Scalar.Functional ℚ b) (x : Scalar.Z ℚ X n) (a : G b) :
    Δ a n (primitive φ x) = φ (Additive.ofMul a) • copy b n x.val := by
  funext ⟨s,g⟩
  rw [Δ_val,Pi.sub_apply,T_apply,primitive_apply,primitive_apply,Pi.smul_apply]
  rw [show φ (Additive.ofMul (g*a)) = φ (Additive.ofMul g) + φ (Additive.ofMul a)
    from map_add φ _ _,add_mul,add_sub_cancel_left]
  rfl

lemma pull_one (b : X) (x : Singular.H ℚ X 1) : pull b 1 x = 0 := by
  obtain ⟨φ,rfl⟩ := (Scalar.character_bijective ℚ b).surjective x
  apply ((D b).zero_iff (copyZ b 1 (Scalar.characterZ b φ))).mpr
  exact ⟨_,d_potential φ⟩

lemma products_le (b : X) (n : ℕ) : products X n ≤ LinearMap.ker (pull b (n+1)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,pull_product,pull_one,LinearMap.map_zero₂]

end Monodromy.Singular.Deck
