module

public import ArbitraryMonodromy.DescendLiftExtract

@[expose] public section

/-! The first-page comparison is natural in morphisms of local systems. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


def changeAbs (f : L ⟶ L') (s : Simplex X p) (u : AbsCycles π s L q) :
    AbsCycles π s L' q :=
  (D k π s).cycleMap q (UCT.coeff Unit (f.app (stalk s)).hom) u

lemma change_inflate (f : L ⟶ L') (s : Simplex X p) (u : AbsCycles π s L q) :
    act π s (p+q) (f.app (stalk s)).hom (inflate π s L q u) =
      inflate π s L' q (changeAbs f s u) :=
  act_baseCup (s := s) (π := π) (q := q) (f.app (stalk s)).hom rfl u.val

lemma change_observe (f : L ⟶ L') (s : Simplex X p) (n : ℕ) (z : (complex k π L).C) :
    act π s n (f.app (stalk s)).hom (observe π s L n z) =
      observe π s L' n ((coeff π f).map z) :=
  funext fun a => (view_change (π := π) (s := s) f (z n) a).symm

lemma Shift.extract_natural (h : Shift k π) (f : L ⟶ L') (s : Simplex X p)
    (x : (complex k π L).E 1 (p,q)) :
    h.extract L' s q ((coeff π f).onE 1 (p,q) x) =
      hom π s q (f.app (stalk s)).hom (h.extract L s q x) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨u,hu⟩ := (D k π s).onto q _ (h.extract L s q ((complex k π L).cl 1 _ z))
  have H := ((h.extract_spec s z u).mp hu.symm).act_mem (f.app (stalk s)).hom
  rw [map_sub,Shift.observed,change_observe,change_inflate] at H
  rw [← hu,Hom.onE_cl]
  exact (h.extract_spec s _ (changeAbs f s u)).mpr H

namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


theorem read_natural (f : L ⟶ L') (p q : ℕ) (x : (complex k π L).E 1 (p,q)) :
    C.read L' p q ((coeff π f).onE 1 (p,q) x) =
      Singular.change (C.F.rowMap f q) p (C.read L p q x) := by
  funext s
  rw [read_apply,Shift.extract_natural]
  exact C.B.liftEquiv_natural C.h C.ha f s q _

end Calculation
end Monodromy.Singular.Lift
