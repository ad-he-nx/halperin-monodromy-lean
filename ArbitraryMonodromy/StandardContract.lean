module

public import ArbitraryMonodromy.StandardCone

@[expose] public section

/-! The first vertex contracts the ordered simplex cochain complex. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

def h : Vec k p (n+1) →ₗ[k] Vec k p n where
  toFun x f := if e : f 0 ≠ 0 then x (up f e) else 0
  map_add' x y := by funext f; by_cases he : f 0 = 0 <;> simp [he]
  map_smul' c x := by funext f; by_cases he : f 0 = 0 <;> simp [he]

lemma h_pos (x : Vec k p (n+1)) (f : Face n p) (e : f 0 ≠ 0) : h x f = x (up f e) := by
  change (if u : f 0 ≠ 0 then x (up f u) else 0) = _
  rw [dite_eq_left e]

lemma h_zero (x : Vec k p (n+1)) (f : Face n p) (e : f 0 = 0) : h x f = 0 := by
  change (if u : f 0 ≠ 0 then x (up f u) else 0) = _
  rw [dite_eq_right (not_not.mpr e)]

lemma contract_zero (x : Vec k p 0) (f : Face 0 p) :
    h (d x) f + x (vertex p) = x f := by
  by_cases e : f 0 = 0
  · have eq : f = vertex p := RelEmbedding.ext fun i => by rw [show i = 0 by omega]; exact e
    rw [h_zero _ f e,zero_add,eq]
  · have eq : (dropFace 0 1).trans (up f e) = vertex p := by
      apply RelEmbedding.ext
      intro i
      change up f e (dropFace 0 1 i) = _
      rw [show i = 0 by omega,drop_keep 0 0]
      rfl
    rw [h_pos _ _ e,d_apply]
    simp [sum_range_succ,up_tail,eq]

lemma contract_next (x : Vec k p (n+1)) (f : Face (n+1) p) :
    d (h x) f + h (d x) f = x f := by
  by_cases e : f 0 = 0
  · rw [h_zero _ f e,add_zero,d_apply,sum_range_succ']
    have hv (r : ℕ) : h x ((dropFace n (r+1)).trans f) = 0 := by
      apply h_zero
      change f (dropFace n (r+1) 0) = 0
      rw [drop_keep,e]
    simp only [hv,mul_zero,sum_const_zero,zero_add,pow_zero,one_mul,h_pos _ _ (tail_pos f),
      tail_up f e]
  · rw [h_pos _ _ e,d_apply,d_apply,sum_range_succ' (n := n+2)]
    have hv (r : ℕ) : (-1:k)^(r+1) * x ((dropFace (n+1) (r+1)).trans (up f e)) =
        -((-1:k)^r * h x ((dropFace n r).trans f)) := by
      rw [h_pos _ _ (face_pos f e r),up_face,pow_succ,mul_neg_one,neg_mul]
    simp only [hv,sum_neg_distrib,up_tail,pow_zero,one_mul,← add_assoc,add_neg_cancel,zero_add]

def contract (k : Type) [Field k] (p : ℕ) : (diagram k).Contract p where
  aug := LinearMap.proj (vertex p)
  h _ := h
  aug_unit := rfl
  zero x := by
    funext a
    change h (d x) a + x (vertex p) * 1 = x a
    rw [mul_one]
    exact contract_zero _ _
  succ _ x := funext (contract_next x)

end Monodromy.PL.Standard

