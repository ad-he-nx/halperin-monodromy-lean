module

public import ArbitraryMonodromy.AlexanderWhitney

@[expose] public section

/-! The two terms in which the cofaces skip over the vertex shared
by the front and back faces have opposite signs. This gives Leibniz
on representatives and well-defined products on cohomology. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L M N : System k X}


lemma splice {V : Type*} [AddCommGroup V] (k : Type u) [Field k] [Module k V]
    {a b t : ℕ} (e : a+b=t) (f g h : ℕ → V)
    (first : ∀ i, i ≤ a → f i = g i) (last : ∀ j, f (a+1+j) = h (j+1))
    (mid : g (a+1) = h 0) :
    ∑ i ∈ range (t+2), (-1 : k)^i • f i =
      (∑ i ∈ range (a+2), (-1 : k)^i • g i) +
      (-1 : k)^a • ∑ j ∈ range (b+2), (-1 : k)^j • h j := by
  rw [show t+2 = a+1+(b+1) by omega,sum_range_add,
    sum_range_succ (n := a+1) (f := fun i => (-1 : k)^i • g i),
    sum_range_succ' (n := b+1) (f := fun i => (-1 : k)^i • h i)]
  have he : ∑ i ∈ range (a+1), (-1 : k)^i • f i =
      ∑ i ∈ range (a+1), (-1 : k)^i • g i := by
    refine sum_congr rfl fun i hi => ?_
    rw [first i (by have := mem_range.mp hi; omega)]
  have he' : ∑ j ∈ range (b+1), (-1 : k)^(a+1+j) • f (a+1+j) =
      (-1 : k)^a • ∑ j ∈ range (b+1), (-1 : k)^(j+1) • h (j+1) := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [last,smul_smul,← pow_add,show a+1+j = a+(j+1) by omega]
  rw [he,he',mid,smul_add,pow_zero,one_smul,pow_succ,mul_neg_one,neg_smul]
  abel

theorem leibniz (c : Pair L M N) {a b t : ℕ} (e : a+b=t)
    (x : (S.C a).obj L) (y : (S.C b).obj M) :
    S.d t N (S.cup c a b t e x y) =
      S.cup c (a+1) b (t+1) (by omega) (S.d a L x) y +
      (-1 : k)^a • S.cup c a (b+1) (t+1) (by omega) x (S.d b M y) := by
  let f := fun i => S.pull N (omitAt t i) (S.cup c a b t e x y)
  let g := fun i => S.cup c (a+1) b (t+1) (by omega) (S.pull L (omitAt a i) x) y
  let h := fun j => S.cup c a (b+1) (t+1) (by omega) x (S.pull M (omitAt b j) y)
  have he := splice k e f g h (by
    intro i hi
    simp only [f,g,cup,LinearMap.compl₁₂_apply,S.pull_mul,S.pull_comp,
      first_front e,first_back e i hi]) (by
    intro j
    simp only [f,h,cup,LinearMap.compl₁₂_apply,S.pull_mul,S.pull_comp,
      last_front e,last_back e]) (by
    simp only [g,h,cup,LinearMap.compl₁₂_apply,S.pull_comp,middle_front e,middle_back e])
  simp only [d_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact he

def cochains : CochainData.{u,v,w} k X where
  C := S.C
  additive := S.additive
  d := S.d
  dd := S.dd
  d_natural n _ _ := S.d_natural n
  sectionC := S.sectionC 0
  section_closed := S.section_closed
  natural := S.natural 0
  cup := S.cup
  closed := by
    intro L M N c a b t e x y hx hy
    rw [S.leibniz,hx,hy,map_zero,LinearMap.zero_apply,map_zero,smul_zero,add_zero]
  boundary_left := by
    intro L M N c a b t e x y hy
    exact ⟨S.cup c a b t e x y,by rw [S.leibniz,hy,map_zero,smul_zero,add_zero]⟩
  boundary_right := by
    intro L M N c a b t e x y hx
    refine ⟨(-1 : k)^a • S.cup c a b t e x y,?_⟩
    rw [map_smul,S.leibniz,hx,map_zero,LinearMap.zero_apply,zero_add,smul_smul,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_smul]
  left_unit := S.left
  right_unit := S.right
  cup_natural := S.cup_natural

end Monodromy.LocalSystems.SimplexData
