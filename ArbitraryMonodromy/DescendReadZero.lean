module

public import ArbitraryMonodromy.DescendVertex

@[expose] public section

/-! Evaluation of the first comparison in column zero is literal
restriction to each fibre, followed by canonical trivialization. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


lemma vertex_point (x : X) (z : (complex k π L).Z 1 (0,n)) :
    vertexMap π (ContinuousMap.const (Delta 0) x) (L.obj ⟨x⟩) n
      ((D k π _).toH n _ (pointCycle (ContinuousMap.const _ x) z)) =
    Vertical.trivialH π L n x (Vertical.firstColumn π L n ((complex k π L).cl 1 _ z) x) := by
  let s := ContinuousMap.const (Delta 0) x
  let c := Vertical.onCycles π le_rfl L n x z
  change _ = (Singular.D k _).change n (Vertical.trivial π L x).hom
    ((Singular.D k _).toH n _ c)
  erw [vertexMap,Semi.Theory.induce_toH,CochainData.change_toH]
  apply congrArg ((Singular.D k (Vertical.fiber π x)).toH n _)
  apply Subtype.ext
  funext a
  change (L.map (fromFibre π s a).link).hom (z.val n ((fromFibre π s a).σ)) =
    ((Vertical.trivial π L x).hom.app ⟨a (first n)⟩).hom (c.val a)
  unfold s
  erw [link_point,Vertical.trivial_app]
  rfl

namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


lemma vertex_liftEquiv (L : System k X) (s : Simplex X p) (n : ℕ)
    (u : H π s (L.obj (stalk s)) n) :
    C.B.rowEquiv C.h L n (stalk s) (C.B.liftEquiv C.h C.ha L s n u) =
      vertexMap π s (L.obj (stalk s)) n u := by
  obtain ⟨u,rfl⟩ := (C.ha.restrict s _ n).2 u
  rw [vertexMap_restrict]
  exact (congrArg (C.B.rowEquiv C.h L n (stalk s))
    (C.B.liftEquiv_restrict C.h C.ha L s n u)).trans
      (C.B.read_apply C.h L s (first p) n u)

lemma read_zero_point (L : System k X) (n : ℕ) (z : (complex k π L).E 1 (0,n)) (x : X) :
    point (C.read L 0 n z) x = C.B.atPoint C.h L n x (Vertical.firstColumn π L n z x) := by
  obtain ⟨z,rfl⟩ := Filtered.repr z
  apply (C.B.rowEquiv C.h L n ⟨x⟩).injective
  let s := ContinuousMap.const (Delta 0) x
  change C.B.rowEquiv C.h L n (stalk s)
    (C.read L 0 n ((complex k π L).cl 1 _ z) s) = _
  erw [read_apply,Shift.extract_point,vertex_liftEquiv,C.B.rowEquiv_atPoint]
  exact vertex_point x z

theorem read_zero (L : System k X) (n : ℕ) (z : (complex k π L).E 1 (0,n)) :
    C.read L 0 n z = C.B.firstColumn C.h L n z := by
  funext s
  exact (point_simplex (C.read L 0 n z) s).symm.trans (C.read_zero_point L n z (s (first 0)))

end Calculation
end Monodromy.Singular.Lift
