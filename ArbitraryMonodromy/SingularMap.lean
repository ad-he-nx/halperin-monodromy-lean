module

public import ArbitraryMonodromy.SingularH0
public import ArbitraryMonodromy.SingularPullback

@[expose] public section

/-! Pullback of singular cochains along a continuous map, preserving
products, section classes and the coboundary. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {E : Type w} [TopologicalSpace E] {L M N : System k X}
    (f : ContinuousMap E X) {m n : ℕ}

lemma edge_post (σ : Simplex E n) (p q : Delta n) :
    edge (f.comp σ) p q = (FundamentalGroupoid.map f).map (edge σ p q) := by
  change (Path.Homotopic.Quotient.map (segment p q) (f.comp σ)) = _
  rw [Path.Homotopic.Quotient.map_comp]
  rfl

def pre (L : System k X) (n : ℕ) :
    (C n).obj L →ₗ[k] (C n).obj ((pullback f).obj L) where
  toFun x σ := x (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pre_natural (g : L ⟶ M) (x : (C n).obj L) :
    pre f M n (((C n).map g).hom x) =
      ((C n).map ((pullback f).map g)).hom (pre f L n x) := rfl

lemma pre_pull (g : Fin (m+1) →o Fin (n+1)) (x : (C m).obj L) :
    pre f L n (pull L g x) = pull ((pullback f).obj L) g (pre f L m x) := by
  apply funext
  intro σ
  change (L.map (edge (f.comp σ) (onDelta g (first m)) (first n))).hom _ = _
  rw [edge_post]
  rfl

lemma pre_section (u : Global L) : pre f L n (sectionC n u) = sectionC n (u.pullback f) := rfl

lemma pre_mul (c : Pair L M N) (x : (C n).obj L) (y : (C n).obj M) :
    pre f N n (mul c n x y) = mul (c.pullback f) n (pre f L n x) (pre f M n y) := rfl

abbrev D (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] := (data k X).cochains

lemma d_sum (x : (C n).obj L) :
    (D k X).d n L x = ∑ i ∈ Finset.range (n+2), (-1 : k)^i • pull L (SimplexData.omitAt n i) x :=
  (data k X).d_apply n L x

lemma pre_d (x : (C n).obj L) :
    pre f L (n+1) ((D k X).d n L x) = (D k E).d n ((pullback f).obj L) (pre f L n x) := by
  rw [d_sum,d_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg ((-1 : k)^i • ·) (pre_pull f (SimplexData.omitAt n i) x)

lemma pre_cup (c : Pair L M N) {a b t : ℕ} (e : a+b=t)
    (x : (C a).obj L) (y : (C b).obj M) :
    pre f N t ((D k X).cup c a b t e x y) =
      (D k E).cup (c.pullback f) a b t e (pre f L a x) (pre f M b y) := by
  change pre f N t (mul c t (pull L (SimplexData.front e) x) (pull M (SimplexData.back e) y)) = _
  rw [pre_mul,pre_pull,pre_pull]
  rfl

end Monodromy.Singular
