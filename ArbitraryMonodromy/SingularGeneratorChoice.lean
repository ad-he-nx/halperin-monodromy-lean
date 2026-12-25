module

public import ArbitraryMonodromy.SingularGeneratorInduction
public import ArbitraryMonodromy.SingularJet
public import ArbitraryMonodromy.DescendDGAH
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-! A choice of the minimal generators needed in one degree.
We add a complement to the image on cohomology and kill precisely
the kernel in the next degree. Both choices are linear. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B : DGA k} {n i : ℕ}

def representatives (A : DGA k) (n : ℕ) : A.H n →ₗ[k] A.Z n :=
  ((A.toH n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (A.onto n))).choose

theorem toH_representatives (A : DGA k) (x : A.H n) : A.toH n (A.representatives n x) = x :=
  DFunLike.congr_fun
    ((A.toH n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (A.onto n))).choose_spec x

namespace Hom
variable (f : A.Hom B)

def addSpace (n : ℕ) : Submodule k (B.H n) := (LinearMap.range (f.mapH n)).exists_isCompl.choose

lemma add_compl (n : ℕ) :
    IsCompl (LinearMap.range (f.mapH n)) (f.addSpace n) :=
  (LinearMap.range (f.mapH n)).exists_isCompl.choose_spec

abbrev killSpace (n : ℕ) := LinearMap.ker (f.mapH (n+1))

def rel (n : ℕ) : f.killSpace n →ₗ[k] A.Z (n+1) :=
  (A.representatives (n+1)).comp (f.killSpace n).subtype

lemma rel_class (w : f.killSpace n) : A.toH (n+1) (f.rel n w) = w.val :=
  A.toH_representatives _

lemma rel_exact (w : f.killSpace n) :
    ∃ b, B.d n b = f.map (n+1) (f.rel n w).val := by
  change ∃ b, B.d n b = (f.mapZ (n+1) (f.rel n w)).val
  rw [← B.zero_iff,← f.mapH_toH,rel_class]
  exact w.property

def rel_image (n : ℕ) : f.killSpace n →ₗ[k] B.obj (n+1) :=
  ((f.map (n+1)).comp (A.Z (n+1)).subtype).comp (f.rel n)

lemma primitive_exists (n : ℕ) :
    ∃ p : f.killSpace n →ₗ[k] B.obj n, ∀ w, B.d n (p w) = f.map (n+1) (f.rel n w).val := by
  let z := (f.rel_image n).codRestrict (LinearMap.range (B.d n)) (fun w => f.rel_exact w)
  obtain ⟨p,hp⟩ := Module.projective_lifting_property (B.d n).rangeRestrict z
    (LinearMap.range_eq_top.mp (B.d n).range_rangeRestrict)
  exact ⟨p,fun w => congrArg Subtype.val (DFunLike.congr_fun hp w)⟩

def primitive (n : ℕ) : f.killSpace n →ₗ[k] B.obj n :=
  (f.primitive_exists n).choose

lemma primitive_d (w : f.killSpace n) : B.d n (f.primitive n w) = f.map (n+1) (f.rel n w).val :=
  (f.primitive_exists n).choose_spec w

def gens (n : ℕ) : A.Generators n where
  V := ModuleCat.of k (f.addSpace n × f.killSpace n)
  δ := (A.Z (n+1)).subtype.comp ((f.rel n).comp (LinearMap.snd _ _ _))
  closed x := A.closed_of_mem (f.rel n x.2)

abbrev algebra (n : ℕ) : DGA k := (f.gens n).adjoin

abbrev includeOld (n : ℕ) : A.Hom (f.algebra n) := (f.gens n).incl

def newGen (n : ℕ) : f.addSpace n × f.killSpace n →ₗ[k] (f.algebra n).obj n :=
  (f.gens n).generator

lemma newGen_d (v : f.addSpace n) (w : f.killSpace n) :
    (f.algebra n).d n (f.newGen n (v,w)) = (f.includeOld n).map (n+1) (f.rel n w).val :=
  (f.gens n).generator_d _

lemma at_degree (h : A.Reduced) (hn : 1 < n) (x : (f.algebra n).obj n) :
    ∃ a v w, (f.includeOld n).map n a + f.newGen n (v,w) = x := by
  obtain ⟨a,u,he⟩ := (f.gens n).at_degree h hn x
  exact ⟨a,u.1,u.2,he⟩

def assignment (n : ℕ) : (f.gens n).Test where
  T := B
  base := f
  image := LinearMap.coprod
    ((B.Z n).subtype.comp ((B.representatives n).comp (f.addSpace n).subtype)) (f.primitive n)
  differential x := by
    change B.d n ((B.representatives n x.1.val).val + f.primitive n x.2) = _
    rw [map_add,B.closed_of_mem,zero_add,f.primitive_d]
    rfl

def extend (n : ℕ) : (f.algebra n).Hom B := (f.assignment n).lift

lemma extend_old (n : ℕ) (x : A.obj i) :
    (f.extend n).map i ((f.includeOld n).map i x) = f.map i x := rfl

lemma extend_gen (v : f.addSpace n) (w : f.killSpace n) :
    (f.extend n).map n (f.newGen n (v,w)) = (B.representatives n v.val).val + f.primitive n w := rfl

lemma extend_old_H (n : ℕ) (x : A.H i) :
    (f.extend n).mapH i ((f.includeOld n).mapH i x) = f.mapH i x := by
  obtain ⟨z,rfl⟩ := A.onto i x
  rfl

end Hom
end Monodromy.PL.DGA
