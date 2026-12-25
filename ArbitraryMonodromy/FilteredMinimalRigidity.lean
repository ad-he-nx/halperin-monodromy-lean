module

public import ArbitraryMonodromy.FilteredMinimalProducts
public import ArbitraryMonodromy.SingularGradedFree

@[expose] public section

/-! Rigidity of simply connected minimal differential algebras.
A quasi-isomorphism into a free graded model is already bijective
on the underlying algebra, and identifies the indecomposables.
No dimension, basis or finite-type assumption is needed. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B C : DGA k} {i j l n : ℕ}

structure FreeGraded (B : DGA k) where
  V (n : ℕ) : ModuleCat.{0} k
  gen (n : ℕ) : V n →ₗ[k] B.obj (n+2)
  split (n : ℕ) (x : B.obj (n+2)) :
    ∃ a ∈ B.decomposable (n+2), ∃ v, a + gen n v = x
  extend (A : DGA k) (s : ∀ i, V i →ₗ[k] A.obj (i+2)) :
    ∃ g : B.GradedHom A, ∀ i v, g.map (i+2) (gen i v) = s i v

namespace FreeGraded
variable (P : FreeGraded B)

lemma fixes (b : B.Reduced) (u : B.GradedHom B)
    (h : ∀ j, j+2 < n → ∀ v, u.map (j+2) (P.gen j v) = P.gen j v) :
    ∀ i < n, ∀ y, u.map i y = y := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi y
    match i with
    | 0 =>
      obtain ⟨c,rfl⟩ := b.degreeZero y
      rw [map_smul,u.map_unit]
    | 1 => rw [b.degreeOne y,map_zero]
    | j+2 =>
      obtain ⟨a,ha,v,rfl⟩ := P.split j y
      rw [map_add,h j hi,u.fixes_products b (n:=j+2)
        (fun l hl => ih l hl (lt_trans hl hi)) (by omega) _ ha]

include P in
lemma partial_inverse (b : B.Reduced) (f : A.Hom B)
    (low : ∀ i < n, Function.Bijective (f.map i)) :
    ∃ g : B.GradedHom A, f.PartialInverse g n := by
  let s : ∀ i, B.obj i →ₗ[k] A.obj i := fun i =>
    if h : i < n then (LinearEquiv.ofBijective (f.map i) (low i h)).symm.toLinearMap else 0
  obtain ⟨g,hg⟩ := P.extend A (fun j => (s (j+2)).comp (P.gen j))
  have hr : ∀ i < n, ∀ y, f.map i (g.map i y) = y := by
    apply P.fixes b (f.graded.comp g)
    intro j hj v
    change f.map (j+2) (g.map (j+2) _) = _
    rw [hg,LinearMap.comp_apply,show s (j+2) = _ from dite_eq_left hj]
    exact (LinearEquiv.ofBijective _ (low _ hj)).apply_symm_apply _
  exact ⟨g,⟨fun i hi x => (low i hi).1 (hr i hi (f.map i x)),hr⟩⟩

end FreeGraded

lemma Reduced.d_zero (a : A.Reduced) (x : A.obj 0) : A.d 0 x = 0 := by
  obtain ⟨c,rfl⟩ := a.degreeZero x
  rw [map_smul,A.closed,smul_zero]

namespace Hom
variable (f : A.Hom B)

theorem rigidity (q : f.QuasiIso) (a : A.Reduced) (am : A.MinimalDifferential)
    (b : B.Reduced) (bm : B.MinimalDifferential) (P : FreeGraded B) (i : ℕ) :
    Function.Bijective (f.map i) := by
  induction i using Nat.strong_induction_on with
  | ind i low =>
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · constructor
      · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
        exact fun x hx => f.kernel_closed q low x (a.d_zero x) hx
      · intro y
        obtain ⟨x,_,hx⟩ := f.cycles_onto q (fun _ _ => by omega) y (b.d_zero y)
        exact ⟨x,hx⟩
    obtain ⟨g,hg⟩ := P.partial_inverse b f low
    exact hg.bijective q a am b bm hi

def equivQ (q : f.QuasiIso) (a : A.Reduced) (am : A.MinimalDifferential)
    (b : B.Reduced) (bm : B.MinimalDifferential) (P : FreeGraded B) (i : ℕ) :
    A.Q i ≃ₗ[k] B.Q i :=
  LinearEquiv.ofBijective (f.mapQ i) (f.mapQ_bijective (f.rigidity q a am b bm P) i)

end Hom

namespace Minimal

def gradedFree (B : DGA k) (h : B.unit ≠ 0) : FreeGraded (limit B) where
  V i := (generators B i).V
  gen := generator B
  split i x := by
    obtain ⟨a,v,ha⟩ := split B x
    exact ⟨_,old_product B a,v,ha⟩
  extend A s := free B A h s

def compareQ (f : A.Hom (limit B)) (q : f.QuasiIso) (a : A.Reduced)
    (am : A.MinimalDifferential) (h : B.unit ≠ 0) (i : ℕ) :
    A.Q (i+2) ≃ₗ[k] (generators B i).V :=
  (f.equivQ q a am (limit_reduced B) (limit_minimal B) (gradedFree B h) _).trans
    (indecomposables B i).symm

lemma compareQ_mk (f : A.Hom (limit B)) (q : f.QuasiIso) (a : A.Reduced)
    (am : A.MinimalDifferential) (h : B.unit ≠ 0) (x : A.obj (i+2)) :
    indecomposables B i (compareQ f q a am h i ((A.decomposable (i+2)).mkQ x)) =
      ((limit B).decomposable (i+2)).mkQ (f.map (i+2) x) :=
  (indecomposables B i).apply_symm_apply _

end Minimal
end Monodromy.PL.DGA
