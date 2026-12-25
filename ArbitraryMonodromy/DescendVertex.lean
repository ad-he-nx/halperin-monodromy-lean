module

public import ArbitraryMonodromy.DescendCalculation
public import ArbitraryMonodromy.DescendUCTColumnNatural

@[expose] public section

/-! Evaluation over the first vertex. In base degree zero the
extracted cocycle is the restriction of the original cochain. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


def vertexMap (π : C(Y,X)) (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ) :
    H π s V n →ₗ[k] Ordinary V (Fib.fibre π (s (first p))) n :=
  (Semi.classicalTheory _ V).induce (theory π s V) (fromVertex π s) n

lemma vertexMap_restrict (s : Simplex X p) (u : Ordinary V (Fib.Over π s) n) :
    vertexMap π s V n (restrict π s V n u) =
      induce V (Fib.incl π s (first p) rfl) n u := by
  obtain ⟨z,rfl⟩ := (Singular.D k _).onto n (constant _ V) u
  rw [restrict_toH,vertexMap,Semi.Theory.induce_toH,induce_toH]
  apply congrArg ((Singular.D k _).toH _ _)
  apply Subtype.ext
  funext a
  let x : Simplex (Fib.Over π s) n → V := z.val
  exact congrArg x (incl_fromFibre π s a)

def pointCycle (s : Simplex X 0) (z : (complex k π L).Z 1 (0,n)) : AbsCycles π s L n :=
  ⟨observe π s L n z.val,by
    change d π s (L.obj (stalk s)) n (observe π s L n z.val) = 0
    rw [← observe_diff]
    exact view_vanish (p := 0) (((mem_F π).mp (memZ.mp z.property).2 (n+1)).1)⟩

lemma pointCycle_inflate (s : Simplex X 0) (z : (complex k π L).Z 1 (0,n)) :
    Shift.observed (q := n) s z = inflate π s L n (pointCycle s z) := by
  have E (m : ℕ) (e : 0+n=m) :
      observe π s L m z.val = baseCup π s (L.obj (stalk s)) e (pointCycle s z).val := by
    have hm : n=m := by omega
    subst hm
    exact (baseCup_zero (π := π) (s := s) (V := L.obj (stalk s)) (q := n)
      (pointCycle s z).val).symm
  exact E _ rfl

lemma Shift.extract_point (h : Shift k π) (s : Simplex X 0)
    (z : (complex k π L).Z 1 (0,n)) :
    h.extract L s n ((complex k π L).cl 1 _ z) =
      (D k π s).toH n _ (pointCycle s z) := by
  rw [h.extract_spec,pointCycle_inflate,sub_self]
  exact relExact_zero _ _ _ _

lemma edge_point (x : X) (u v : Delta 0) :
    edge (ContinuousMap.const (Delta 0) x) u v = 𝟙 (FundamentalGroupoid.mk x) := by
  have h : u = v := (inferInstance : Subsingleton (Convexity.StdSimplex ℝ (Fin 1))).elim _ _
  subst v
  exact edge_refl _ _

lemma link_point (x : X) (a : Simplex (Fib.fibre π x) n) :
    (fromFibre π (ContinuousMap.const (Delta 0) x) a).link =
      eqToHom (show FundamentalGroupoid.mk (π (a (first n)).val) = ⟨x⟩ from
        congrArg _ (a (first n)).property) := by
  erw [link,edge_point,Category.comp_id]
  rfl

end Monodromy.Singular.Lift
