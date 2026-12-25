module

public import ArbitraryMonodromy.PureMod

@[expose] public section

/-! Explicit exterior multiplication homotopies and their linear combinations. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

/-- A homotopy raising exterior degree by one and preserving each
submodule defined by reduction modulo an ideal. -/
structure Homotopy (F : Seq) (g : S) where
  op : space F →ₗ[k] space F
  raise : ∀ {i} {x : space F}, x ∈ layer F i → op x ∈ layer F (i+1)
  comm : ∀ r x, op (scale F r x) = scale F r (op x)
  reduce : ∀ {J : Ideal S} {x : space F}, x ∈ modSpace J F → op x ∈ modSpace J F
  equation : ∀ x, d F (op x) + op (d F x) = scale F g x

namespace Homotopy
variable {g r : MvPolynomial ι k}

def head (f : S × ℤ) (F : Seq) : Homotopy (f::F) f.1 where
  op := (0 : space F × space F →ₗ[k] space F).prod
    (LinearMap.fst k (space F) (space F))
  raise := by
    rintro i ⟨x,y⟩ h
    change (0,x) ∈ _
    refine ⟨Submodule.zero_mem _,?_⟩
    change x ∈ layer F (i+1-1)
    rw [add_sub_cancel_right]
    exact h.1
  comm := by
    rintro r ⟨x,y⟩
    change (0,scale F r x) = scale (f::F) r (0,x)
    erw [scale_pair,map_zero]
  reduce := by
    rintro J ⟨x,y⟩ h
    change (0,x) ∈ _
    exact ⟨Submodule.zero_mem _,h.1⟩
  equation := by
    rintro ⟨x,y⟩
    change (show space F × space F from d (f::F) (0,x)) + ((0 : space F),(d (f::F) (x,y)).1) = _
    erw [d_pair f 0 x,d_pair f x y,scale_pair,
      map_zero,zero_add]
    exact Prod.ext (add_zero _) (neg_add_cancel_left _ _)

def tail (f : S × ℤ) (H : Homotopy F g) : Homotopy (f::F) g where
  op := H.op.prodMap (-H.op)
  raise := by
    rintro i ⟨x,y⟩ h
    refine ⟨H.raise (x := x) h.1,?_⟩
    change -H.op y ∈ layer F (i+1-1)
    rw [show i+1-1 = i-1+1 by omega]
    exact Submodule.neg_mem _ (H.raise h.2)
  comm := by
    rintro r ⟨x,y⟩
    change (H.op (scale F r x),-H.op (scale F r y)) = scale (f::F) r (H.op x,-H.op y)
    erw [scale_pair,H.comm,H.comm,map_neg]
  reduce := by
    rintro J ⟨x,y⟩ h
    exact ⟨H.reduce (x := x) h.1,(modSpace J F).neg_mem (H.reduce (x := y) h.2)⟩
  equation := by
    rintro ⟨x,y⟩
    change (show space F × space F from d (f::F) (H.op x,-H.op y)) + (H.op ((d (f::F) (x,y)).1),
      -H.op ((d (f::F) (x,y)).2)) = _
    erw [d_pair f (H.op x) _,d_pair f x y,scale_pair]
    apply Prod.ext
    · change d F (H.op x) + scale F f.1 (-H.op y) + H.op (d F x + scale F f.1 y) = _
      rw [map_neg,map_add,H.comm,add_add_add_comm,neg_add_cancel,add_zero]
      exact H.equation x
    · change -d F (-H.op y) + -H.op (-d F y) = _
      rw [map_neg,map_neg,neg_neg,neg_neg]
      exact H.equation y

def zero (F : Seq) : Homotopy F 0 where
  op := 0
  raise _ := Submodule.zero_mem _
  comm _ _ := (map_zero _).symm
  reduce _ := Submodule.zero_mem _
  equation x := by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,zero_add,scale_zero]

def add (H : Homotopy F g) (K : Homotopy F r) : Homotopy F (g+r) where
  op := H.op + K.op
  raise h := Submodule.add_mem _ (H.raise h) (K.raise h)
  comm _ _ := by rw [LinearMap.add_apply,LinearMap.add_apply,H.comm,K.comm,map_add]
  reduce h := Submodule.add_mem _ (H.reduce h) (K.reduce h)
  equation x := by
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,add_add_add_comm,H.equation,K.equation,scale_add]

def mul (H : Homotopy F g) (r : S) : Homotopy F (r*g) where
  op := (scale F r).comp H.op
  raise h := scale_layer _ (H.raise h)
  comm _ _ := by rw [LinearMap.comp_apply,LinearMap.comp_apply,H.comm,scale_comm]
  reduce h := scale_mod _ (H.reduce h)
  equation x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,d_scale,← map_add,H.equation,scale_mul]

end Homotopy


end Monodromy.Pure
