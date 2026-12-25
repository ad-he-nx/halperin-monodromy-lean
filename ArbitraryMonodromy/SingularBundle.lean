module

public import ArbitraryMonodromy.SingularModel
public import ArbitraryMonodromy.RowProducts

@[expose] public section

/-! Transport on the graded fibre algebra. The linear map on the direct
sum preserves products by the cup naturality law on homogeneous classes.
Its surjectivity forces preservation of the unit. -/

noncomputable section
namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {x y z : FundamentalGroupoid X}

def linear (f : x ⟶ y) : A x ≃ₗ[k] A y :=
  (M x).equiv.symm.trans ((onTotal (h.move f)).trans (M y).equiv)

lemma linear_embed (f : x ⟶ y) (n : ℕ) (u : H k (fibre π x.as) n) :
    M.linear h f ((M x).embed n u) = (M y).embed n (h.move f n u) := by
  change M.linear h f ((M x).equiv (single n u)) = (M y).equiv (single n (h.move f n u))
  rw [linear,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,onTotal_single]

lemma linear_mul (f : x ⟶ y) : ∀ a b, M.linear h f (a*b) = M.linear h f a * M.linear h f b := by
  refine (M x).induction _ (by simp) ?_ ?_
  · intro i u
    refine (M x).induction _ (by simp) ?_ ?_
    · intro j v
      rw [← Model.embed_cup,linear_embed,linear_embed,linear_embed,h.move_cup,Model.embed_cup]
    · intro a b ha hb
      rw [mul_add,map_add,ha,hb,map_add,mul_add]
  · intro a b ha hb c
    rw [add_mul,map_add,ha,hb,map_add,add_mul]

lemma linear_one (f : x ⟶ y) : M.linear h f 1 = 1 := by
  obtain ⟨a,ha⟩ := (M.linear h f).surjective 1
  simpa only [one_mul,ha,mul_one] using (M.linear_mul h f 1 a).symm

def algebra (f : x ⟶ y) : A x →ₐ[k] A y :=
  AlgHom.ofLinearMap (M.linear h f).toLinearMap (M.linear_one h f) (M.linear_mul h f)

lemma algebra_embed (f : x ⟶ y) (n : ℕ) (u : H k (fibre π x.as) n) :
    M.algebra h f ((M x).embed n u) = (M y).embed n (h.move f n u) :=
  M.linear_embed h f n u

lemma algebra_id (x : FundamentalGroupoid X) :
    M.algebra h (𝟙 x) = AlgHom.id k (A x) := by
  apply AlgHom.ext
  refine (M x).induction _ (by simp) ?_ ?_
  · intro i u
    rw [algebra_embed,h.move_id]
    rfl
  · intro a b ha hb
    rw [map_add,ha,hb,map_add]

lemma algebra_comp (f : x ⟶ y) (g : y ⟶ z) :
    M.algebra h (f ≫ g) = (M.algebra h g).comp (M.algebra h f) := by
  apply AlgHom.ext
  refine (M x).induction _ (by simp) ?_ ?_
  · intro i u
    rw [AlgHom.comp_apply,algebra_embed,h.move_comp,algebra_embed,algebra_embed]
  · intro a b ha hb
    rw [map_add,ha,hb,map_add]

def toFibre : Fibre k A where
  map := M.algebra h
  id := M.algebra_id h
  comp := M.algebra_comp h
  grade x := (M x).grade
  stable := by
    intro x y f i a ha
    cases i with
    | ofNat n =>
      obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp ha
      exact LinearMap.mem_range.mpr ⟨_,(M.algebra_embed h f n u).symm⟩
    | negSucc n =>
      change a = 0 at ha
      exact show M.algebra h f a = 0 by rw [ha,map_zero]

lemma map_embed (f : x ⟶ y) (n : ℕ) (u : H k (fibre π x.as) n) :
    (M.toFibre h).map f ((M x).embed n u) = (M y).embed n (h.move f n u) :=
  M.algebra_embed h f n u

lemma gradeMap_degree (f : x ⟶ y) (n : ℕ) (u : H k (fibre π x.as) n) :
    (M.toFibre h).gradeMap f n ((M x).degree n u) = (M y).degree n (h.move f n u) :=
  Subtype.ext (M.map_embed h f n u)

lemma graded : (M.toFibre h).Graded := by
  intro x i j a b ha hb
  cases i with
  | negSucc i =>
    change a = 0 at ha
    rw [ha,zero_mul]
    exact Submodule.zero_mem _
  | ofNat i =>
    cases j with
    | negSucc j =>
      change b = 0 at hb
      rw [hb,mul_zero]
      exact Submodule.zero_mem _
    | ofNat j =>
      obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp ha
      obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hb
      exact LinearMap.mem_range.mpr ⟨cupH u v,(M x).embed_cup u v⟩

lemma product_degree (x : FundamentalGroupoid X) {i j : ℕ}
    (u : H k (fibre π x.as) i) (v : H k (fibre π x.as) j) :
    Fibre.product (M.graded h) x (Int.natCast_add i j).symm
      ((M x).degree i u) ((M x).degree j v) = (M x).degree (i+j) (cupH u v) :=
  Subtype.ext ((M x).embed_cup u v).symm

end Monodromy.Singular.Fib.Bundle
