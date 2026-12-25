module

public import ArbitraryMonodromy.FirstRow

@[expose] public section

/-! A natural calculation of the first page with its differential
induces a natural comparison on page two. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    {F : Fibre k A} {N R : System k X}


abbrev coeff (π : ContinuousMap Y X) (f : M ⟶ N) :=
  (filtrationData k π).filteredMap f

structure FirstFormula (π : ContinuousMap Y X) (F : Fibre k A) where
  row : ∀ M i, FirstRow π M (F.row M i) i
  natural : ∀ {M N} (f : M ⟶ N) i n x,
    (row N i).read n ((coeff π f).onE 1 (n,i) x) =
      (((base k X).C n).map (F.rowMap f i)).hom ((row M i).read n x)

namespace FirstFormula
variable (I : FirstFormula π F)
local notation "D" => base k X

lemma natural_cohomology (f : M ⟶ N) (i : ℤ) (n : ℕ) (x : (complex k π M).E 2 (n,i)) :
    (I.row N i).descend n ((coeff π f).onE 2 (n,i) x) =
      (D).change n (F.rowMap f i) ((I.row M i).descend n x) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  rw [Hom.onE_cl, FirstRow.descend_cl, FirstRow.descend_cl,CochainData.change_toH]
  apply congrArg ((D).toH n _)
  apply Subtype.ext
  rw [CochainData.cycleMap_val,FirstRow.cycle_val,FirstRow.cycle_val]
  exact I.natural f i n ((complex k π M).forgetZ 1 (n,i) z)

def iso (normal : Normalization k X) (M : System k X) (i : ℤ) :
    ∀ a : ℤ, ModuleCat.of k ((complex k π M).E 2 (a,i)) ≅ ((D).H a).obj (F.row M i)
  | .ofNat n =>
    (LinearEquiv.ofBijective ((I.row M i).descend n) ((I.row M i).bijective normal n)).toModuleIso
  | .negSucc n => (quadrant π M 2 (.negSucc n) i (.inl (by omega))).isoZero ≪≫
      (ModuleCat.isZero_iff_subsingleton.mpr ((D).negative _ (by omega) (F.row M i))).isoZero.symm

def second (normal : Normalization k X) : Comparison π F where
  iso M a i := I.iso normal M i a
  natural := by
    intro M N f a i
    cases a with
    | ofNat n =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext (I.natural_cohomology f i n)
    | negSucc n =>
      exact (quadrant π M 2 (.negSucc n) i (.inl (by omega))).eq_of_src _ _

end FirstFormula
end Monodromy.Singular
