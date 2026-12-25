module

public import ArbitraryMonodromy.FilteredDeckData
public import ArbitraryMonodromy.FilteredDeckForms
public import ArbitraryMonodromy.FilteredDeckComparison

@[expose] public section

/-! The acyclic models comparison on simplicial sets, with compatibility
for the product and for pullback on both sides. -/

noncomputable section
namespace Monodromy.PL.Shape
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Standard
variable {A B : Shape} {p q n i j t : ℕ}

namespace Read

def read (A : Shape) (n : ℕ) :
    (diagram ℚ).deckForms A n ≃ₗ[ℚ] A.W n where
  toFun x s := x.val n s (RelEmbedding.refl (· ≤ ·))
  invFun x := ⟨fun _ s f => x (A.face s f.toOrderHom),by
    intro p q f s
    funext g
    exact congrArg x (A.face_comp s f.toOrderHom g.toOrderHom).symm⟩
  left_inv x := by
    apply Subtype.ext
    funext p s f
    exact (congrFun (x.property f s) (RelEmbedding.refl (· ≤ ·))).symm
  right_inv x := funext fun s => congrArg x (A.face_id s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lookup (x : (diagram ℚ).deckForms A n) (s : A.obj p) (f : Face n p) :
    x.val p s f = read A n x (A.face s f.toOrderHom) :=
  congrFun (x.property f s) (RelEmbedding.refl (· ≤ ·))

lemma read_d (x : (diagram ℚ).deckForms A n) :
    read A (n+1) ((diagram ℚ).deckD A n x) = A.d n (read A n x) := by
  funext s
  change Standard.d (x.val (n+1) s) (RelEmbedding.refl (· ≤ ·)) = A.d n (read A n x) s
  erw [Standard.d_apply,Shape.d_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((-1:ℚ)^i * ·) (lookup x s (dropFace n i))

lemma read_cup (a : (diagram ℚ).deckForms A i) (b : (diagram ℚ).deckForms A j) :
    read A (i+j) ((product ℚ).deckTimes A i j _ rfl a b) =
      A.D.cup (scalarPair ℚ Unit) i j (i+j) rfl (read A i a) (read A j b) := by
  funext s
  exact congrArg₂ (· * ·) (lookup a s (frontFace (show i+j=i+j from rfl)))
    (lookup b s (backFace (show i+j=i+j from rfl)))

variable (A)

def cycles (n : ℕ) : (diagram ℚ).deckZ A n ≃ₗ[ℚ] A.Z n :=
  LinearEquiv.ofBijective
    (((read A n).toLinearMap.comp ((diagram ℚ).deckZ A n).subtype).codRestrict _ (by
      intro x
      change A.d n (read A n x.val) = 0
      erw [← read_d,show (diagram ℚ).deckD A n x.val = 0 from x.property,map_zero]))
    ⟨by
      intro x y h
      apply Subtype.ext
      exact (read A n).injective (congrArg Subtype.val h), by
      intro z
      obtain ⟨x,hx⟩ := (read A n).surjective z.val
      have hz : (diagram ℚ).deckD A n x = 0 := by
        apply (read A (n+1)).injective
        rw [read_d,hx,map_zero]
        exact z.property
      exact ⟨⟨x,hz⟩,Subtype.ext hx⟩⟩

lemma map_boundaries (n : ℕ) :
    Submodule.map (cycles A n).toLinearMap ((diagram ℚ).deckBoundaries A n) =
      A.D.boundaries n (constant Unit (ModuleCat.of ℚ ℚ)) := by
  cases n with
  | zero =>
    rw [Diagram.deckBoundaries,Submodule.map_bot,CochainData.boundaries]
  | succ n =>
    rw [Diagram.deckBoundaries,CochainData.boundaries]
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨read A n ((diagram ℚ).deckRaw A a), Subtype.ext (read_d ((diagram ℚ).deckRaw A a)).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨z,rfl⟩ := (read A n).surjective a
      exact ⟨_,⟨z,rfl⟩,Subtype.ext (read_d z)⟩

def equivalence (n : ℕ) : (diagram ℚ).deckH A n ≃ₗ[ℚ] A.H n :=
  Submodule.Quotient.equiv _ _ (cycles A n) (map_boundaries A n)

lemma equivalence_toH (z : (diagram ℚ).deckZ A n) :
    equivalence A n ((diagram ℚ).deckToH A n z) = cls (cycles A n z) := rfl

lemma equivalence_cup (x : (diagram ℚ).deckH A i) (y : (diagram ℚ).deckH A j) :
    equivalence A (i+j) ((product ℚ).deckCup A i j x y) =
      Shape.cupH (equivalence A i x) (equivalence A j y) := by
  obtain ⟨a,rfl⟩ := (diagram ℚ).deckOnto A i x
  obtain ⟨b,rfl⟩ := (diagram ℚ).deckOnto A j y
  apply congrArg (cls (A := A) (n := i+j))
  exact Subtype.ext (read_cup ((diagram ℚ).deckRaw A a.val) ((diagram ℚ).deckRaw A b.val))

end Read

def equiv (A : Shape) (n : ℕ) : A.forms.H n ≃ₗ[ℚ] A.H n :=
  (Diagram.deckEquivalence (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
    (Standard.contract ℚ) (Standard.extend ℚ) A n).trans (Read.equivalence A n)

theorem equiv_cup (x : A.forms.H i) (y : A.forms.H j) :
    A.equiv (i+j) (A.forms.cup i j x y) = Shape.cupH (A.equiv i x) (A.equiv j y) := by
  let e := Diagram.deckEquivalence (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
    (Standard.contract ℚ) (Standard.extend ℚ) A
  exact (congrArg (Read.equivalence A (i+j))
    (Diagram.deckEquivalence_cup (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
      (Standard.contract ℚ) (Standard.extend ℚ) A (DGA.product Cylinder.cone)
        (Standard.product ℚ) x y)).trans (Read.equivalence_cup A (e i x) (e j y))

theorem Hom.equiv_pull (f : A.Hom B) (n : ℕ) (x : B.forms.H n) :
    A.equiv n (f.pull.mapH n x) = f.pullH n (B.equiv n x) := by
  obtain ⟨x,rfl⟩ := B.forms.onto n x
  rfl

theorem Hom.quasiIso (f : A.Hom B) (h : ∀ n : ℕ, Function.Bijective (f.pullH n)) :
    f.pull.QuasiIso := by
  intro n
  have he : A.equiv n ∘ f.pull.mapH n = f.pullH n ∘ B.equiv n :=
    funext (f.equiv_pull n)
  have hc : Function.Bijective (A.equiv n ∘ f.pull.mapH n) := he.symm ▸
    (h n).comp (B.equiv n).bijective
  refine ⟨fun x y hxy => hc.1 (congrArg (A.equiv n) hxy),fun x => ?_⟩
  obtain ⟨y,hy⟩ := hc.2 (A.equiv n x)
  exact ⟨y,(A.equiv n).injective hy⟩

end Monodromy.PL.Shape
