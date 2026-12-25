module

public import ArbitraryMonodromy.Series
public import ArbitraryMonodromy.FilteredPage

@[expose] public section

/-! The differential of a pure polynomial–exterior model as a sequence of mapping cones. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

/-- Recursive exterior decomposition K(f,F) = K(F) ⊕ e_f K(F). -/
def space : Seq → ModuleCat.{max u v} k
  | [] => ModuleCat.of k S
  | _ :: l => ModuleCat.of k (space l × space l)

def scale : ∀ F : Seq, S → space F →ₗ[k] space F
  | [], g => LinearMap.mul k S g
  | _ :: F, g => (scale F g).prodMap (scale F g)

def d : ∀ F : Seq, space F →ₗ[k] space F
  | [] => 0
  | f :: F => ((d F).coprod (scale F f.1)).prod ((0 : space F →ₗ[k] space F).coprod (-d F))

lemma scale_pair (f : S × ℤ) (g : S) (x y : space F) :
    scale (f::F) g (x,y) = (scale F g x,scale F g y) := rfl

lemma d_pair (f : S × ℤ) (x y : space F) :
    d (f::F) (x,y) = (d F x + scale F f.1 y,-d F y) := by
  change (_,0 + -(d F y)) = (_, -d F y)
  rw [zero_add]
  rfl

lemma scale_add (g h : S) (x : space F) :
    scale F (g+h) x = scale F g x + scale F h x := by
  induction F with
  | nil => exact add_mul g h (show S from x)
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact Prod.ext (ih a) (ih b)

lemma scale_zero (x : space F) : scale F 0 x = 0 := by
  induction F with
  | nil => exact zero_mul (show S from x)
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact Prod.ext (ih a) (ih b)

lemma scale_mul (g h : S) (x : space F) :
    scale F (g*h) x = scale F g (scale F h x) := by
  induction F with
  | nil => exact mul_assoc g h (show S from x)
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact Prod.ext (ih a) (ih b)

lemma scale_comm (g h : S) (x : space F) :
    scale F g (scale F h x) = scale F h (scale F g x) := by
  rw [← scale_mul, mul_comm,scale_mul]

lemma d_scale (g : S) (x : space F) : d F (scale F g x) = scale F g (d F x) := by
  induction F with
  | nil => exact (map_zero _).symm
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    erw [scale_pair,d_pair,d_pair,scale_pair,ih,ih,map_add,map_neg,scale_comm f.1 g b]

lemma square (x : space F) : d F (d F x) = 0 := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    erw [d_pair f a b,d_pair,map_add,d_scale,ih,map_neg,map_neg,ih,zero_add,add_neg_cancel,neg_zero,neg_zero]
    rfl


end Monodromy.Pure
