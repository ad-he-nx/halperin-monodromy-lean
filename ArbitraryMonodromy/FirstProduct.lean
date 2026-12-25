module

public import ArbitraryMonodromy.FirstFormula

@[expose] public section

/-! Multiplicativity of the first-page identification descends to
page two by passage to cycles and boundaries. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    {F : Fibre k A} {N R : System k X}


namespace FirstFormula
variable (I : FirstFormula π F) (gr : F.Graded)

lemma sumNat {a b t : ℕ} {i j l : ℤ} (e : a+b=t) (f : i+j=l) :
    ((↑a,i) : Index) + ((b : ℤ),j) = ((t : ℤ),l) :=
  sumIndex (show (a : ℤ) + (b : ℤ) = (t : ℤ) by omega) f

def Multiplicative : Prop :=
  ∀ {M N R} (c : LocalSystems.Pair M N R) {a b t : ℕ} {i j l : ℤ} (e : a+b=t) (f : i+j=l)
    (x : (complex k π M).E 1 (a,i)) (y : (complex k π N).E 1 (b,j)),
      (I.row R l).read t ((pairing π k c).onE 1 (sumNat e f) x y) =
        Serre.sign k (i*b) • (base k X).cup (Fibre.pair gr c f) a b t e
          ((I.row M i).read a x) ((I.row N j).read b y)

variable {gr}
lemma product_nat (h : I.Multiplicative gr)
    (c : LocalSystems.Pair M N R) {a b t : ℕ} {i j l : ℤ} (e : a+b=t) (f : i+j=l)
    (x : (complex k π M).E 2 (a,i)) (y : (complex k π N).E 2 (b,j)) :
    (I.row R l).descend t ((pairing π k c).onE 2 (sumNat e f) x y) =
      Serre.sign k (i*b) • (base k X).natCup (Fibre.pair gr c f) a b t e
        ((I.row M i).descend a x) ((I.row N j).descend b y) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨w,rfl⟩ := Filtered.repr y
  erw [Filtered.Pair.onE_cl, FirstRow.descend_cl, FirstRow.descend_cl,FirstRow.descend_cl,
    CochainData.natCup_toH,← map_smul]
  apply congrArg ((base k X).toH t _)
  apply Subtype.ext
  erw [FirstRow.cycle_val,Submodule.coe_smul_of_tower,CochainData.cycleCup_val,
    FirstRow.cycle_val,FirstRow.cycle_val]
  exact h c e f ((complex k π M).forgetZ 1 (a,i) z) ((complex k π N).forgetZ 1 (b,j) w)

theorem product (normal : Normalization k X) (h : I.Multiplicative gr) :
    ProductComparison π F (I.second normal) gr := by
  intro M N R c a i b j t l e f x y
  by_cases ha : a < 0
  · have hx : x = 0 := (ModuleCat.isZero_iff_subsingleton.mp
      (quadrant π M 2 a i (.inl ha))).elim _ _
    erw [hx,map_zero,LinearMap.zero_apply,map_zero,map_zero,map_zero,LinearMap.zero_apply,smul_zero]
  by_cases hb : b < 0
  · have hy : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp
      (quadrant π N 2 b j (.inl hb))).elim _ _
    erw [hy,map_zero,map_zero,map_zero,map_zero,smul_zero]
  obtain ⟨a,rfl⟩ : ∃ n : ℕ, (n : ℤ) = a := ⟨a.toNat,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ n : ℕ, (n : ℤ) = b := ⟨b.toNat,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ n : ℕ, (n : ℤ) = t := ⟨t.toNat,by omega⟩
  exact I.product_nat h c (show a+b=t by omega) f x y

theorem collapse [PathConnectedSpace X] (normal : Normalization k X) (b : X)
    (H : WeightedCI (F.grade ⟨b⟩)) (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (field : FieldRange k (A ⟨b⟩)) (cup : I.Multiplicative (F.graded b H)) :
    Pages.Collapse (sequence k π).obj :=
  Singular.collapse π F b H even field (I.second normal) (I.product normal cup)

end FirstFormula
end Monodromy.Singular
