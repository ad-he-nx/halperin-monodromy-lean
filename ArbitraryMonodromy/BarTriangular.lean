module

public import ArbitraryMonodromy.BarChange
public import ArbitraryMonodromy.BarSquare

/-! The fibre-degree filtration. The only differential in its
associated graded pieces is the differential of the base. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {M A B C : DGA ℚ} {n i j l r s : ℕ}


namespace Frame
variable {F : DGA ℚ} (I : Frame F)

def Below (x : I.Pack A n) (k : ℕ) :=
  ∀ i j (e : i+j=n), k ≤ j → ∀ a, I.pr A e a x = 0

def row (e : i+j=n) (v : Fin (I.dim j) → A.obj i) : I.Pack A n :=
  ∑ a, I.put A e (v a) (I.b j a)

lemma pr_row (e : i+j=n) (v : Fin (I.dim j) → A.obj i) (a : Fin (I.dim j)) :
    I.pr A e a (I.row e v) = v a := by
  simp only [row,map_sum,pr_put,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma row_below (e : i+j=n) (v : Fin (I.dim j) → A.obj i) :
    I.Below (I.row e v) (j+1) := by
  intro p q eq h a
  rw [row,map_sum]
  exact Finset.sum_eq_zero fun b _ => I.put_other e eq (by omega) _ _ a

variable {I}
lemma Below.zero {x : I.Pack A n} (h : I.Below x 0) : x = 0 := by
  funext i j e a
  exact h i j e.down (Nat.zero_le _) a

lemma Below.sub {x y : I.Pack A n} {k : ℕ} (h : I.Below x k) (v : I.Below y k) :
    I.Below (x-y) k := by
  intro i j e l a
  rw [map_sub,h _ _ e l,v _ _ e l,sub_zero]

lemma Below.map {x : I.Pack A n} {k : ℕ} (h : I.Below x k) (g : A.Hom B) :
    I.Below (I.map g n x) k := by
  intro i j e l a
  change g.map i (I.pr A e a x) = 0
  rw [h _ _ e l,map_zero]

lemma Below.down {x : I.Pack A n} (h : I.Below x (j+1)) (e : i+j=n)
    (hx : ∀ a, I.pr A e a x = 0) : I.Below x j := by
  intro p q eq l a
  by_cases m : j+1 ≤ q
  · exact h _ _ eq m a
  obtain rfl : q = j := by omega
  obtain rfl : p = i := by omega
  exact hx _

lemma Below.expand {x : I.Pack A n} {k : ℕ} (h : I.Below x k)
    (U : Submodule ℚ (I.Pack A n))
    (ok : ∀ i j (e : i+j=n), j < k → ∀ a y, I.put A e a y ∈ U) :
    x ∈ U := by
  rw [← I.expand x]
  refine U.sum_mem fun j _ => U.sum_mem fun a _ => ?_
  by_cases hj : j.val < k
  · exact ok _ _ _ hj _ _
  have he : x (n-j) j ⟨by omega⟩ a = 0 :=
    h (n-j) j (by omega) (by omega) a
  rw [he,LinearMap.map_zero₂]
  exact U.zero_mem

lemma pr_map (g : A.Hom B) (x : I.Pack A n) (e : i+j=n) (a : Fin (I.dim j)) :
    I.pr B e a (I.map g n x) = g.map i (I.pr A e a x) := rfl

end Frame
namespace Extension
variable (E : Extension M) (I : Frame E.F) (f : M.Hom A)
    (hr : M.Reduced)

include hr

lemma pr_push_low (e : i+j=n) (x : A.obj i) (y : E.F.obj j)
    (h : l+r=n+1) (le : j ≤ r) (a : Fin (I.dim r)) :
    I.pr A h a (E.push I f (by omega : i+(j+1)=n+1) x (E.P.d j (E.lift.map j y))) = 0 := by
  let L := (I.pr A h a).comp (E.push I f (by omega : i+(j+1)=n+1) x)
  suffices hh : E.positive (j+1) ≤ LinearMap.ker L from hh (E.triangular hr y)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,eq,hp,u,v,rfl⟩
  unfold L
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,push_μ]
  exact I.put_other (by omega : i+p+q=n+1) h (by omega : i+p ≠ l) _ _ a

lemma pr_diff (e : i+j=n) {x : I.Pack A n} (h : I.Below x (j+1)) (a : Fin (I.dim j)) :
    I.pr A (by omega : i+1+j=n+1) a (E.diff I f n x) =
      A.d i (I.pr A e a x) := by
  apply h.expand (LinearMap.eqLocus
    ((I.pr A (by omega : i+1+j=n+1) a).comp (E.diff I f n))
    ((A.d i).comp (I.pr A e a)))
  intro p q he hq z y
  rw [LinearMap.mem_eqLocus,LinearMap.comp_apply,LinearMap.comp_apply,diff_put,
    map_add,map_smul,E.pr_push_low I f hr he _ _ _ (by omega),smul_zero,add_zero]
  by_cases hp : p=i
  · subst p
    have eq : q=j := by omega
    subst q
    simp only [Frame.pr,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Frame.put_same,Frame.put_same,map_smul]
  · have hs : I.pr A e a (I.put A he z y) = 0 := I.put_other he e hp z y a
    rw [hs,map_zero]
    exact I.put_other (by omega : p+1+q=n+1) (by omega : i+1+j=n+1) (by omega) _ _ a

lemma diff_below {x : I.Pack A n} {k : ℕ} (h : I.Below x k) :
    I.Below (E.diff I f n x) k := by
  intro i j e hj a
  apply h.expand (LinearMap.ker ((I.pr A e a).comp (E.diff I f n)))
  intro p q eq hq z y
  rw [LinearMap.mem_ker,LinearMap.comp_apply,diff_put,map_add,map_smul,
    E.pr_push_low I f hr eq _ _ e (by omega),smul_zero,add_zero]
  exact I.put_other (by omega : p+1+q=n+1) e (by omega) _ _ a

end Extension
end Monodromy.PL.Bar
