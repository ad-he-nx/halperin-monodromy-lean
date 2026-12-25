module

public import ArbitraryMonodromy.DescendLiftChange
public import ArbitraryMonodromy.LiftRead

@[expose] public section

/-! A class extracted at a face extends to an absolute cocycle on
the simplex. Both coefficient systems are transported back to the
first vertex of the simplex. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


lemma observed_sub (s : Simplex X p) (L : System k X) (f : Fin (m+1) →o Fin (p+1))
    (z : (complex k π L).C) (n : ℕ) :
    act π (s.comp (onDelta f)) n (L.map (edge s (onDelta f (first m)) (first p))).hom
      (observe π (s.comp (onDelta f)) L n z) =
    subC π s f (L.obj (stalk s)) n (observe π s L n z) :=
  funext fun a => view_sub (L := L) (s := s) (π := π) (z n) f a

def toFace (L : System k X) (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : AbsCycles π s L q) : AbsCycles π (s.comp (onDelta f)) L q :=
  (D k π (s.comp (onDelta f))).cycleMap q
    (UCT.coeff Unit (L.map (edge s (first p) (onDelta f (first m)))).hom)
    (subCycles π s f (L.obj (stalk s)) q u)

lemma toFace_back (L : System k X) (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : AbsCycles π s L q) :
    act π (s.comp (onDelta f)) q (L.map (edge s (onDelta f (first m)) (first p))).hom
      (toFace L s f u).val = subC π s f (L.obj (stalk s)) q u.val :=
  funext fun a => act_edge s _ _ (u.val (sub f a))

lemma toFace_inflate (L : System k X) (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : AbsCycles π s L q) :
    act π (s.comp (onDelta f)) (m+q) (L.map
      (edge s (onDelta f (first m)) (first p))).hom
      (inflate π (s.comp (onDelta f)) L q (toFace L s f u)) =
    baseCup π (s.comp (onDelta f)) (L.obj (stalk s)) rfl
      (subC π s f (L.obj (stalk s)) q u.val) := by
  exact (act_baseCup (s := s.comp (onDelta f)) (π := π) (q := q)
    (L.map (edge s (onDelta f (first m)) (first p))).hom rfl (toFace L s f u).val).trans
    (congrArg (baseCup π _ _ rfl) (toFace_back L s f u))

namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


theorem extendFace (L : System k X) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (z : (complex k π L).Z 1 (m,q)) :
    ∃ u : AbsCycles π s L q,
      RelExact (subC π s f (L.obj (stalk s)) (m+q) (observe π s L (m+q) z.val) -
        baseCup π (s.comp (onDelta f)) (L.obj (stalk s)) rfl
          (subC π s f (L.obj (stalk s)) q u.val)) ∧
      pull (C.F.row L q) f (C.read L m q ((complex k π L).cl 1 _ z)) s =
        C.B.liftEquiv C.h C.ha L s q ((D k π s).toH q _ u) := by
  let a := (complex k π L).cl 1 _ z
  obtain ⟨x,hx⟩ := hom_edge_surjective π L s f q
    (C.sh.extract L (s.comp (onDelta f)) q a)
  obtain ⟨y,rfl⟩ := (C.B.subH_bijective C.ha s f (L.obj (stalk s)) q).2 x
  obtain ⟨u,rfl⟩ := (D k π s).onto q _ y
  refine ⟨u,?_,?_⟩
  · have H := (C.sh.extract_spec (s.comp (onDelta f)) z (toFace L s f u)).mp hx.symm
    have H' := H.act_mem (L.map (edge s (onDelta f (first m)) (first p))).hom
    rw [map_sub,toFace_inflate] at H'
    unfold Shift.observed at H'
    exact (observed_sub s L f z.val (m+q)) ▸ H'
  · change ((C.F.row L q).map (edge s (onDelta f (first m)) (first p))).hom
      (C.read L m q a (s.comp (onDelta f))) = _
    rw [read_apply,← hx]
    exact C.B.liftEquiv_reverse C.h C.ha L s f q _

end Calculation
end Monodromy.Singular.Lift
