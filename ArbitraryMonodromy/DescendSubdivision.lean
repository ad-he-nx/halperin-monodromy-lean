module

public import ArbitraryMonodromy.DescendCone

@[expose] public section

/-! Barycentric subdivision and its cochain homotopy to the identity. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open LocalSystems.SimplexData Finset
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {n : ℕ}

abbrev Centre (A : Type v) := ∀ n : ℕ, Vert A n → A
variable (c : Centre A)

def sub : ∀ n, Co k A n →ₗ[k] Co k A n
  | 0 => LinearMap.id
  | n+1 => LinearMap.pi fun v =>
      (LinearMap.proj v).comp (δ.comp ((sub n).comp (cone (c _ v))))

lemma sub_base (f : Co k A 0) : sub c 0 f = f := rfl

lemma sub_succ (f : Co k A (n+1)) (v : Vert A (n+1)) :
    sub c (n+1) f v = δ (sub c n (cone (c _ v) f)) v := rfl

lemma sub_δ (f : Co k A n) : sub c (n+1) (δ f) = δ (sub c n f) := by
  induction n with
  | zero =>
    funext v
    rw [sub_succ,cone_δ_zero,sub_base,map_sub,δ_const,sub_base,sub_zero]
  | succ n ih =>
    funext v
    rw [sub_succ,cone_δ,map_sub,ih,map_sub,dd,sub_zero]

def hom : ∀ n, Co k A (n+1) →ₗ[k] Co k A n
  | 0 => 0
  | n+1 => LinearMap.pi fun v =>
      (LinearMap.proj v).comp
        ((LinearMap.id - sub c (n+1) - δ.comp (hom n)).comp (cone (c _ v)))

lemma hom_zero (f : Co k A 1) : hom c 0 f = 0 := rfl

lemma hom_succ (f : Co k A (n+2)) (v : Vert A (n+1)) :
    hom c (n+1) f v = cone (c _ v) f v - sub c (n+1) (cone (c _ v) f) v -
      δ (hom c n (cone (c _ v) f)) v := rfl

lemma hom_δ (f : Co k A (n+1)) :
    hom c (n+1) (δ f) = f - sub c (n+1) f - δ (hom c n f) := by
  induction n with
  | zero =>
    funext v
    rw [hom_succ,cone_δ,map_sub,sub_δ,sub_base,hom_zero,hom_zero,map_zero,
      Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
    abel
  | succ n ih =>
    funext v
    rw [hom_succ,cone_δ,map_sub,sub_δ,map_sub,ih,map_sub,map_sub,map_sub,dd,
      Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.zero_apply]
    abel

end Monodromy.Singular.Subdivision
