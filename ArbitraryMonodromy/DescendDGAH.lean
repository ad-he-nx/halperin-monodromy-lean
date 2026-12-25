module

public import ArbitraryMonodromy.SingularDGABoundary

@[expose] public section

/-! Ordinary cohomology groups of a commutative differential graded
algebra and the linear maps induced by morphisms of such algebras. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (A : DGA k) {n : ℕ}

def Z (n : ℕ) := LinearMap.ker (A.d n)

def incoming (n : ℕ) : A.obj n →ₗ[k] A.Z (n+1) :=
  (A.d n).codRestrict _ (A.dd n)

def boundaries : ∀ n : ℕ, Submodule k (A.Z n)
  | 0 => ⊥
  | n+1 => LinearMap.range (A.incoming n)

abbrev H (n : ℕ) := A.Z n ⧸ A.boundaries n

def toH (n : ℕ) : A.Z n →ₗ[k] A.H n := (A.boundaries n).mkQ

theorem onto (n : ℕ) : Function.Surjective (A.toH n) :=
  (A.boundaries n).mkQ_surjective

theorem kernel (n : ℕ) : LinearMap.ker (A.toH n) = A.boundaries n :=
  (A.boundaries n).ker_mkQ

theorem zero_iff (z : A.Z (n+1)) :
    A.toH (n+1) z = 0 ↔ ∃ w, A.d n w = z.val := by
  rw [← LinearMap.mem_ker,A.kernel,boundaries,LinearMap.mem_range]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma zero_injective : Function.Injective (A.toH 0) := by
  rw [←LinearMap.ker_eq_bot,A.kernel,boundaries]

lemma closed_of_mem (z : A.Z n) : A.d n z.val = 0 := z.property

namespace Hom
variable {A B C : DGA k} (f : A.Hom B)

def mapZ (n : ℕ) : A.Z n →ₗ[k] B.Z n :=
  ((f.map n).comp (A.Z n).subtype).codRestrict _ (by
    intro x
    change B.d n (f.map n x.val) = 0
    rw [← f.map_d,A.closed_of_mem,map_zero])

lemma mapZ_val (z : A.Z n) : (f.mapZ n z).val = f.map n z.val := rfl

lemma mapZ_incoming (x : A.obj n) :
    f.mapZ (n+1) (A.incoming n x) = B.incoming n (f.map n x) :=
  Subtype.ext (f.map_d n x)

def mapH (n : ℕ) : A.H n →ₗ[k] B.H n :=
  (A.boundaries n).mapQ (B.boundaries n) (f.mapZ n) (by
    cases n with
    | zero => rw [boundaries]; exact bot_le
    | succ n =>
      intro z hz
      obtain ⟨x,rfl⟩ := hz
      exact ⟨_,(f.mapZ_incoming x).symm⟩)

lemma mapH_toH (z : A.Z n) : f.mapH n (A.toH n z) = B.toH n (f.mapZ n z) := rfl

lemma mapH_comp (g : B.Hom C) (n : ℕ) :
    (g.comp f).mapH n = (g.mapH n).comp (f.mapH n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := A.onto n x
  rfl

lemma mapH_id (A : DGA k) (n : ℕ) : (id A).mapH n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := A.onto n x
  rfl

def QuasiIso : Prop := ∀ n, Function.Bijective (f.mapH n)

def equiv (q : f.QuasiIso) (n : ℕ) : A.H n ≃ₗ[k] B.H n :=
  LinearEquiv.ofBijective _ (q n)

end Hom
end Monodromy.PL.DGA
