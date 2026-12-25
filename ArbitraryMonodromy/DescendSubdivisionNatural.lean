module

public import ArbitraryMonodromy.DescendSubdivision

@[expose] public section

/-! The two subdivision operators commute with centre-preserving maps. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open LocalSystems.SimplexData Finset
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {n : ℕ}

def pre (g : A → B) : Co k B n →ₗ[k] Co k A n :=
  LinearMap.funLeft k k (fun v => g ∘ v)

lemma pre_apply (g : A → B) (f : Co k B n) (v : Vert A n) :
    pre g f v = f (g ∘ v) := rfl

lemma pre_δ (g : A → B) (f : Co k B n) : pre g (δ f) = δ (pre g f) := by
  funext v
  rw [pre_apply,δ_apply,δ_apply]
  rfl

lemma pre_cone (g : A → B) (a : A) (f : Co k B (n+1)) :
    pre g (cone (g a) f) = cone a (pre g f) := by
  funext v
  rw [pre_apply,cone_apply,cone_apply,pre_apply]
  apply congrArg f
  funext i
  exact Fin.cases (by rfl) (fun j => by simp) i

variable {c : Centre A} {e : Centre B} {g : A → B}
def Preserves (c : Centre A) (e : Centre B) (g : A → B) : Prop :=
  ∀ n v, e n (g ∘ v) = g (c n v)

lemma Preserves.pre_sub (h : Preserves c e g) (f : Co k B n) :
    pre g (sub e n f) = sub c n (pre g f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    rw [pre_apply,sub_succ,sub_succ,h]
    exact congrFun (by rw [pre_δ,ih,pre_cone] :
      pre g (δ (sub e n (cone (g (c _ v)) f))) = _) v

lemma Preserves.pre_hom (h : Preserves c e g) (f : Co k B (n+1)) :
    pre g (hom e n f) = hom c n (pre g f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    rw [pre_apply,hom_succ,hom_succ,h]
    have he := pre_cone g (c _ v) f
    have hu := h.pre_sub (cone (g (c _ v)) f)
    have ht := pre_δ g (hom e n (cone (g (c _ v)) f))
    rw [he] at hu
    rw [ih,he] at ht
    exact congrArg₂ (·-·) (congrArg₂ (·-·) (congrFun he v) (congrFun hu v)) (congrFun ht v)

end Monodromy.Singular.Subdivision
