module

public import ArbitraryMonodromy.LiftData
public import ArbitraryMonodromy.DescendUCTNatural

@[expose] public section

/-! Restrictions along base simplex operators, coefficient changes
and cup products on the cohomology of simplicial lifts. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m p : ℕ}
    (π : C(Y,X)) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (V : ModuleCat.{u} k) (n : ℕ)


def subC : (Lift π s n → V) →ₗ[k] (Lift π (s.comp (onDelta f)) n → V) where
  toFun x a := x (sub f a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sub_d (x : Lift π s n → V) :
    subC π s f V (n+1) (d π s V n x) = d π (s.comp (onDelta f)) V n (subC π s f V n x) := by
  funext a
  change d π s V n x (sub f a) = _
  rw [d_apply,d_apply]
  rfl

def subCycles :
    (D k π s).cycles n (constant Unit V) →ₗ[k]
      (D k π (s.comp (onDelta f))).cycles n (constant Unit V) :=
  ((subC π s f V n).comp ((D k π s).cycles n (constant Unit V)).subtype).codRestrict _ (by
    intro x
    change d π _ V n (subC π s f V n x.val) = 0
    exact (sub_d π s f V n x.val).symm.trans ((congrArg (subC π s f V (n+1))
      (show d π s V n x.val = 0 from x.property)).trans (map_zero _)))

lemma subBoundaries :
    (D k π s).boundaries n (constant Unit V) ≤
      ((D k π (s.comp (onDelta f))).boundaries n (constant Unit V)).comap
        (subCycles π s f V n) := by
  cases n with
  | zero => rw [CochainData.boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨subC π s f V n z,Subtype.ext (sub_d π s f V n z).symm⟩

def subH : H π s V n →ₗ[k] H π (s.comp (onDelta f)) V n :=
  ((D k π s).boundaries n _).mapQ _ (subCycles π s f V n) (subBoundaries π s f V n)

lemma subH_toH (x : (D k π s).cycles n (constant Unit V)) :
    subH π s f V n ((D k π s).toH n _ x) =
      (D k π (s.comp (onDelta f))).toH n _ (subCycles π s f V n x) := rfl

variable {V} {W U : ModuleCat.{u} k}

def hom (g : V →ₗ[k] W) : H π s V n →ₗ[k] H π s W n :=
  (D k π s).change n (UCT.coeff Unit g)

lemma hom_toH (g : V →ₗ[k] W) (x : (D k π s).cycles n (constant Unit V)) :
    hom π s n g ((D k π s).toH n _ x) =
      (D k π s).toH n _ ((D k π s).cycleMap n (UCT.coeff Unit g) x) := rfl

lemma subH_natural (g : V →ₗ[k] W) (x : H π s V n) :
    subH π s f W n (hom π s n g x) =
      hom π (s.comp (onDelta f)) n g (subH π s f V n x) := by
  obtain ⟨z,rfl⟩ := (D k π s).onto n (constant Unit V) x
  rfl

def cup {i j : ℕ} (B : V →ₗ[k] W →ₗ[k] U) :
    H π s V i →ₗ[k] H π s W j →ₗ[k] H π s U (i+j) :=
  (D k π s).natCup (UCT.pair Unit B) i j (i+j) rfl

lemma subH_cup {i j : ℕ} (B : V →ₗ[k] W →ₗ[k] U) (x : H π s V i) (y : H π s W j) :
    subH π s f U (i+j) (cup π s B x y) =
      cup π (s.comp (onDelta f)) B (subH π s f V i x) (subH π s f W j y) := by
  obtain ⟨z,rfl⟩ := (D k π s).onto i (constant Unit V) x
  obtain ⟨w,rfl⟩ := (D k π s).onto j (constant Unit W) y
  rfl

end Monodromy.Singular.Lift
