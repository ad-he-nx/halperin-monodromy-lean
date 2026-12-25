module

public import ArbitraryMonodromy.FilteredMinimalCycles
public import ArbitraryMonodromy.SingularGraded

@[expose] public section

/-! A graded inverse in degrees below n already controls products
in degree n+1. The absence of degree-one elements is essential. For
a minimal differential this inverse also commutes with the differential
on those products. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B C : DGA k} {i j l n : ℕ}

lemma Reduced.decomposable_le (a : A.Reduced) (s : Submodule k (A.obj i))
    (hi : i ≤ n+1)
    (h : ∀ j l (e : j+l=i), j < n → l < n → ∀ x y, A.mul j l i e x y ∈ s) :
    A.decomposable i ≤ s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,l,e,hj,hl,x,y,rfl⟩
  by_cases ej : j = 1
  · subst j
    rw [a.degreeOne x,LinearMap.map_zero₂]
    exact Submodule.zero_mem _
  by_cases el : l = 1
  · subst l
    rw [a.degreeOne y,map_zero]
    exact Submodule.zero_mem _
  exact h j l e (by omega) (by omega) x y

namespace GradedHom

lemma fixes_products (u : A.GradedHom A) (a : A.Reduced)
    (h : ∀ j < n, ∀ x, u.map j x = x) (hi : i ≤ n+1)
    (x : A.obj i) (hx : x ∈ A.decomposable i) : u.map i x = x := by
  have he : A.decomposable i ≤ LinearMap.ker (u.map i - LinearMap.id) := by
    apply a.decomposable_le _ hi
    intro j l e hj hl x y
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,u.map_mul,h j hj,h l hl,
      sub_self]
  exact sub_eq_zero.mp (he hx)

lemma d_products (g : B.GradedHom A) (b : B.Reduced)
    (h : ∀ j < n, ∀ y, g.map (j+1) (B.d j y) = A.d j (g.map j y)) (hi : i ≤ n+1)
    (y : B.obj i) (hy : y ∈ B.decomposable i) :
    g.map (i+1) (B.d i y) = A.d i (g.map i y) := by
  have he : B.decomposable i ≤
      LinearMap.ker ((g.map (i+1)).comp (B.d i) - (A.d i).comp (g.map i)) := by
    apply b.decomposable_le _ hi
    intro j l e hj hl x z
    subst i
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      B.leibniz,map_add,map_smul,g.map_mul,g.map_mul,g.map_mul,A.leibniz,h j hj,h l hl,sub_self]
  exact sub_eq_zero.mp (he hy)

end GradedHom

namespace Hom

variable (f : A.Hom B) (g : B.GradedHom A)

structure PartialInverse (n : ℕ) : Prop where
  left (i : ℕ) (hi : i < n) (x : A.obj i) : g.map i (f.map i x) = x
  right (i : ℕ) (hi : i < n) (y : B.obj i) : f.map i (g.map i y) = y

variable {f g} (h : PartialInverse f g n)

namespace PartialInverse
include h

lemma left_prod (a : A.Reduced) (hi : i ≤ n+1) (x : A.obj i)
    (hx : x ∈ A.decomposable i) : g.map i (f.map i x) = x :=
  (g.comp f.graded).fixes_products a h.left hi x hx

lemma right_prod (b : B.Reduced) (hi : i ≤ n+1) (y : B.obj i)
    (hy : y ∈ B.decomposable i) : f.map i (g.map i y) = y :=
  (f.graded.comp g).fixes_products b h.right hi y hy

lemma d_low (a : A.Reduced) (am : A.MinimalDifferential) (i : ℕ) (hi : i < n)
    (y : B.obj i) : g.map (i+1) (B.d i y) = A.d i (g.map i y) := by
  have he : A.d i (g.map i y) ∈ A.decomposable (i+1) := by
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · obtain ⟨c,hc⟩ := a.degreeZero (g.map 0 y)
      rw [hc,map_smul,A.closed,smul_zero]
      exact Submodule.zero_mem _
    exact am.decomposes _ hp _
  have hx := h.left_prod a (by omega) _ he
  rwa [f.map_d,h.right i hi] at hx

lemma bijective (q : f.QuasiIso) (a : A.Reduced) (am : A.MinimalDifferential)
    (b : B.Reduced) (bm : B.MinimalDifferential) (hn : 0 < n) :
    Function.Bijective (f.map n) := by
  have low (j : ℕ) (hj : j < n) : Function.Bijective (f.map j) :=
    ⟨Function.LeftInverse.injective (h.left j hj),Function.RightInverse.surjective (h.right j hj)⟩
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply f.kernel_closed q low x _ hx
    have he := h.left_prod a le_rfl _ (am.decomposes _ hn x)
    rwa [f.map_d,hx,map_zero,map_zero,eq_comm] at he
  · intro y
    have hd := bm.decomposes n hn y
    apply f.lift_of_d q low y (g.map (n+1) (B.d n y)) _ (h.right_prod b le_rfl _ hd)
    rw [← g.d_products b (h.d_low a am) le_rfl _ hd,B.dd,map_zero]

end PartialInverse
end Hom
end Monodromy.PL.DGA
