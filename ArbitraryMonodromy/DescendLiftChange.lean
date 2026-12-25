module

public import ArbitraryMonodromy.DescendLiftD1
public import ArbitraryMonodromy.DescendLiftFaceIso
public import ArbitraryMonodromy.LiftExtract
public import ArbitraryMonodromy.FirstFormula

@[expose] public section

/-! Change of coefficients on the relative lift complexes and its
compatibility with the shift and with transport to a face. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


def act (π : C(Y,X)) (s : Simplex X p) (n : ℕ) (g : V →ₗ[k] W) :
    (Lift π s n → V) →ₗ[k] (Lift π s n → W) :=
  (((D k π s).C n).map (UCT.coeff Unit g)).hom

lemma act_apply (g : V →ₗ[k] W) (x : Lift π s n → V) (a : Lift π s n) :
    act π s n g x a = g (x a) := rfl

lemma act_d (g : V →ₗ[k] W) (x : Lift π s n → V) :
    act π s (n+1) g (d π s V n x) = d π s W n (act π s n g x) :=
  ((D k π s).d_natural n (UCT.coeff Unit g) x).symm

lemma act_baseCup (g : V →ₗ[k] W) (e : p+q=n) (x : Lift π s q → V) :
    act π s n g (baseCup π s V e x) = baseCup π s W e (act π s q g x) := by
  funext a
  rw [act_apply,baseCup_apply,baseCup_apply]
  split
  · rfl
  · exact map_zero _

lemma RelExact.act_mem {x : Lift π s n → V} (hx : RelExact x) (g : V →ₗ[k] W) :
    RelExact (act π s n g x) := by
  cases n with
  | zero =>
    rw [RelExact] at *
    rw [hx,map_zero]
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨act π s n g y,?_,(act_d g y).symm⟩
    intro a ha
    rw [act_apply,hy a ha,map_zero]

lemma hom_retract (π : C(Y,X)) (s : Simplex X p) (n : ℕ) (g : V →ₗ[k] W)
    (r : W →ₗ[k] V) (he : ∀ v, r (g v) = v) (x : H π s V n) :
    hom π s n r (hom π s n g x) = x := by
  obtain ⟨z,rfl⟩ := (D k π s).onto n _ x
  rw [hom_toH,hom_toH]
  apply congrArg ((D k π s).toH _ _)
  exact Subtype.ext (funext fun a => he (z.val a))

lemma act_edge (s : Simplex X p) (a b : Delta p) (v : L.obj ⟨s a⟩) :
    (L.map (edge s b a)).hom ((L.map (edge s a b)).hom v) = v := by
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,
    edge_trans,edge_refl,L.map_id,ModuleCat.hom_id,LinearMap.id_apply]

lemma hom_edge_surjective (π : C(Y,X)) (L : System k X) (s : Simplex X p)
    (f : Fin (m+1) →o Fin (p+1)) (n : ℕ) :
    Function.Surjective (hom π (s.comp (onDelta f)) n
      (L.map (edge s (first p) (onDelta f (first m)))).hom) :=
  fun x => ⟨_,hom_retract π _ n (L.map (edge s (onDelta f (first m)) (first p))).hom _
    (act_edge s _ _) x⟩

end Monodromy.Singular.Lift
