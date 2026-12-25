module

public import ArbitraryMonodromy.DescendGysin

@[expose] public section

/-! The d₂ differential of an oriented circle fibration is cup
product with the transgression of its fibre generator, up to the
cohomological Leibniz sign. -/

noncomputable section
namespace Monodromy.Singular.Fib.Gysin
open LocalSystems CategoryTheory CategoryTheory.Limits Filtered
universe u v
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    (G : Gysin k A π) {q : ℤ}

def toE (a : ℕ) (hq : q = 0 ∨ q = 1) : H k X a ≃ₗ[k] (T k π).E 2 (a,q) :=
  (((cohomology k X).H a).mapIso (G.rowIso hq)).toLinearEquiv.trans
    (G.I.iso (scalars k X) a q).toLinearEquiv.symm

lemma toE_val (a : ℕ) (hq : q = 0 ∨ q = 1) (x : H k X a) :
    (G.I.iso (scalars k X) a q).hom.hom (G.toE a hq x) =
      (((cohomology k X).H a).map (G.rowIso hq).hom).hom x := by
  exact (G.I.iso (scalars k X) a q).toLinearEquiv.apply_symm_apply _

abbrev lower (a : ℕ) := G.toE a (q := 0) (.inl rfl)
abbrev upper (a : ℕ) := G.toE a (q := 1) (.inr rfl)

abbrev pair (k : Type u) [Field k] (π : C(Y,X)) :
    Filtered.Pair (T k π) (T k π) (T k π) := pairing π k (scalarPair k X)

lemma toE_cup {a b : ℕ} (hq : q = 0 ∨ q = 1) (x : H k X a) (y : H k X b) :
    (pair k π).onE 2 (sumIndex (Int.natCast_add a b).symm (zero_add q))
      (G.lower a x) (G.toE b hq y) = G.toE (a+b) hq (cupH x y) := by
  apply (G.I.iso (scalars k X) (a+b : ℕ) q).toLinearEquiv.injective
  change (G.I.iso (scalars k X) (a+b : ℕ) q).hom.hom _ =
    (G.I.iso (scalars k X) (a+b : ℕ) q).hom.hom _
  have he := G.product (scalarPair k X) (Int.natCast_add a b).symm (zero_add q)
    (G.lower a x) (G.toE b hq y)
  erw [lower,G.toE_val a (q := 0) (.inl rfl) x,G.toE_val b hq y,zero_mul,show Serre.sign k 0 = 1 by simp [Serre.sign],one_smul] at he
  rw [G.toE_val]
  apply he.trans
  exact ((cohomology k X).cup_natural (G.square hq) a b (a+b : ℕ)
    (Int.natCast_add a b).symm x y).symm

lemma step (a : ℕ) : Rel 2 ((a : ℤ),1) ((↑(a+2) : ℤ),0) :=
  sumIndex (by omega) rfl

def euler : H k X 2 :=
  (G.lower 2).symm ((T k π).δ (step 0) (G.upper 0 (oneH k X)))

lemma transgress : (T k π).δ (step 0) (G.upper 0 (oneH k X)) = G.lower 2 G.euler :=
  ((G.lower 2).apply_symm_apply _).symm

lemma right (a : ℕ) (x : H k X a) : cupH x (oneH k X) = x :=
  scalarProduct_right x

theorem differential (a : ℕ) (x : H k X a) :
    (T k π).δ (step a) (G.upper a x) =
      Serre.sign k a • G.lower (a+2) (cupH x G.euler) := by
  have ht := G.rows ((a:ℤ)+2) (-1) (by decide) (by decide)
  have he := (pair k π).leibniz_E
    (show Rel 2 (a,0) ((a:ℤ)+2,-1) from rfl) (step 0) (step a)
    (sumIndex (Int.natCast_add a 0).symm (zero_add 1))
    (sumIndex (by omega) (by decide))
    (sumIndex (Int.natCast_add a 2).symm (zero_add 0))
    (G.lower a x) (G.upper 0 (oneH k X))
  have h0 := ht.elim ((T k π).δ (show Rel 2 (a,0) ((a:ℤ)+2,-1) from rfl) (G.lower a x)) 0
  erw [h0,LinearMap.map_zero₂,zero_add,G.transgress,G.toE_cup (q := 1) (.inr rfl) x (oneH k X),G.toE_cup (q := 0) (.inl rfl) x G.euler,right] at he
  rw [show total ((a:ℤ),0) = ↑a from add_zero _] at he
  exact he

end Monodromy.Singular.Fib.Gysin
