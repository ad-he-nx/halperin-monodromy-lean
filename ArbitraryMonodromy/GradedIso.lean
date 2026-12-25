module

public import ArbitraryMonodromy.CompleteIntersection
public import ArbitraryMonodromy.Rational

@[expose] public section

/-! Transport of derivations and equivariant retractions between
isomorphic graded algebras. -/

noncomputable section
namespace Monodromy.GradedIso
open Module Transfer
variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {V : ℤ → Submodule k A} {W : ℤ → Submodule k B}
    (e : GradedIso V W) {s : ℤ}

def endo : End k A ≃ₐ[k] End k B := e.alg.toLinearEquiv.conjAlgEquiv k

lemma endo_apply (f : End k A) (y : B) : e.endo f y = e.alg (f (e.alg.symm y)) := rfl

lemma shift {f : End k A} (h : Shift V s f) : Shift W s (e.endo f) := by
  intro d y hy
  rw [endo_apply, e.mem]
  exact h _ _ ((e.symm.mem _ _).mpr hy)

def deriv (D : Derivation k A A) : Derivation k B B :=
  Derivation.mk' (e.endo D.toLinearMap) (by
    intro x y
    simp only [endo_apply, show ∀ x, D.toLinearMap x = D x from fun _ => rfl, map_mul, D.leibniz, smul_eq_mul,
      map_add, AlgEquiv.apply_symm_apply])

lemma deriv_zero {D : Derivation k A A} (h : e.deriv D = 0) : D = 0 := by
  have hh : e.endo D.toLinearMap = 0 := congrArg Derivation.toLinearMap h
  have hD := e.endo.injective (hh.trans (map_zero _).symm)
  exact Derivation.ext fun x => DFunLike.congr_fun hD x

lemma deriv_nil {D : Derivation k A A} (h : IsNilpotent D.toLinearMap) :
    IsNilpotent (e.deriv D).toLinearMap := h.map e.endo

def bilinear : (A →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (B →ₗ[k] B →ₗ[k] B) :=
  e.alg.toLinearEquiv.arrowCongr e.endo.toLinearEquiv

lemma bilinear_apply (a : A →ₗ[k] A →ₗ[k] A) (x y : B) :
    e.bilinear a x y = e.alg (a (e.alg.symm x) (e.alg.symm y)) := rfl

lemma map_defect (f : End k A) : e.bilinear (defect f) = defect (e.endo f) := by
  ext x y
  simp only [bilinear_apply, defect_apply, endo_apply, map_mul, map_sub, AlgEquiv.apply_symm_apply]

lemma map_conjugate (g h : End k A) (a : A →ₗ[k] A →ₗ[k] A) :
    e.bilinear (conjugate g h a) = conjugate (e.endo g) (e.endo h) (e.bilinear a) := by
  ext x y
  simp only [conjugate_apply, bilinear_apply, endo_apply, AlgEquiv.symm_apply_apply]

lemma preserves {g : End k A} (hg : Preserves V g) : Preserves W (e.endo g) :=
  ⟨fun x y => by simp only [endo_apply, map_mul, hg.mul], e.shift hg.shift⟩

lemma pair {g h : End k A} (P : InversePair V g h) : InversePair W (e.endo g) (e.endo h) := by
  refine ⟨e.preserves P.direct, e.preserves P.reverse, ?_, ?_⟩
  · change e.endo g * e.endo h = 1
    rw [← map_mul, show g * h = 1 from P.left, map_one]
  · change e.endo h * e.endo g = 1
    rw [← map_mul, show h * g = 1 from P.right, map_one]

def pull (L : Splitting W s) : Splitting V s where
  proj := e.endo.symm.toLinearMap.comp (L.proj.comp e.bilinear.toLinearMap)
  shift a := e.symm.shift (L.shift (e.bilinear a))
  inverse := by
    intro f hf
    change e.endo.symm (L.proj (e.bilinear (defect f))) = f
    rw [e.map_defect, L.inverse _ (e.shift hf), AlgEquiv.symm_apply_apply]
  equiv := by
    intro g h P a x
    change e.alg.symm (L.proj (e.bilinear (conjugate g h a)) (e.alg x)) =
      g (e.alg.symm (L.proj (e.bilinear a) (e.alg (h x))))
    rw [map_conjugate, L.equiv _ _ (e.pair P)]
    simp only [endo_apply, AlgEquiv.symm_apply_apply]

end Monodromy.GradedIso
