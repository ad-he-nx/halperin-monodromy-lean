module

public import ArbitraryMonodromy.SingularHopfAtlas
public import ArbitraryMonodromy.SingularRetraction
public import ArbitraryMonodromy.SingularTransport

@[expose] public section

/-! The fibre identifications for the Hopf bundle are compatible with
all path transports in singular cohomology. An initial lift of a path
can be adjusted by a path in the circle so as to hit any chosen unit
vector in the last fibre. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf
open Singular Singular.Fib CategoryTheory
open scoped unitInterval
universe u
variable {ι : Type} [Fintype ι] {a b : Lines ι} (p : Path a b)

lemma path_lift :
    ∃ q : C(I,S ι), q 0 = representative a ∧ q 1 = representative b ∧
      ∀ t, proj ι (q t) = p t := by
  let r : C(I × Unit,Lines ι) := ⟨fun x => p x.1,by fun_prop⟩
  obtain ⟨G,hG,eG⟩ := (atlas ι).liftsOver Unit (ContinuousMap.const Unit (representative a)) r
    (fun _ => (proj_rep _).trans p.source.symm)
  obtain ⟨c,hc⟩ := act_transitive (v := G (1,())) (w := representative b)
    ((proj_rep _).trans ((eG 1 ()).trans p.target).symm)
  let := connected_T
  obtain ⟨d⟩ := PathConnectedSpace.joined identity c
  let q : C(I,S ι) := ⟨fun t => act (d t) (G (t,())),
    continuous_act.comp (d.continuous.prodMk (G.continuous.comp
      (continuous_id.prodMk continuous_const)))⟩
  refine ⟨q,?_,?_,?_⟩
  · change act (d 0) (G (0,())) = _
    rw [d.source,act_identity,hG]
    rfl
  · change act (d 1) (G (1,())) = _
    rw [d.target,hc]
  · intro t
    exact (act_proj _ _).trans (eG t ())

lemma path_family :
    ((incl (proj ι) p.toContinuousMap 0 p.source).comp (circle ι a).toContinuousMap).Homotopic
      ((incl (proj ι) p.toContinuousMap 1 p.target).comp (circle ι b).toContinuousMap) := by
  obtain ⟨q,hq₀,hq₁,hq⟩ := path_lift p
  refine ⟨{
    toFun x := ⟨(x.1,act x.2 (q x.1)),(act_proj _ _).trans (hq _)⟩
    continuous_toFun := (continuous_fst.prodMk
      (continuous_act.comp (continuous_snd.prodMk
        (q.continuous.comp continuous_fst)))).subtype_mk _
    map_zero_left c := Subtype.ext (Prod.ext rfl (congrArg (act c) hq₀))
    map_one_left c := Subtype.ext (Prod.ext rfl (congrArg (act c) hq₁))
  }⟩

lemma restrict_path (k : Type u) [Field k] (n : ℕ)
    (x : H k (Over (proj ι) p.toContinuousMap) n) :
    mapH k (circle ι a).toContinuousMap n
      (mapH k (incl (proj ι) p.toContinuousMap 0 p.source) n x) =
    mapH k (circle ι b).toContinuousMap n
      (mapH k (incl (proj ι) p.toContinuousMap 1 p.target) n x) := by
  have he := induce_homotopic (ModuleCat.of k k) (path_family p) n
  rw [induce_comp,induce_comp] at he
  exact LinearMap.congr_fun he x

theorem transport (k : Type u) [Field k] (n : ℕ) (x : H k (fibre (proj ι) a) n) :
    mapH k (circle ι b).toContinuousMap n (((disk ι).serre.condition k).transport p n x) =
      mapH k (circle ι a).toContinuousMap n x := by
  let h := (disk ι).serre.condition k
  obtain ⟨y,rfl⟩ := (h.line_at p.toContinuousMap 0 p.source n).2 x
  rw [h.transport_restrict]
  exact (restrict_path p k n y).symm

theorem natural (ι : Type) [Fintype ι] (k : Type u) [Field k] (n : ℕ)
    (x y : FundamentalGroupoid (Lines ι)) (g : x ⟶ y)
    (z : H k (fibre (proj ι) x.as) n) :
    mapH k (circle ι y.as).toContinuousMap n (((disk ι).serre.condition k).move g n z) =
      mapH k (circle ι x.as).toContinuousMap n z := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x.as y.as from g)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = g at hp
  subst g
  exact transport p k n z

theorem trivial (ι : Type) [Fintype ι] (k : Type u) [Field k] (n : ℕ)
    (x : FundamentalGroupoid (Lines ι)) (g : x ⟶ x)
    (z : H k (fibre (proj ι) x.as) n) :
    ((disk ι).serre.condition k).move g n z = z :=
  (homotopyEquiv (ModuleCat.of k k) (circle ι x.as).toHomotopyEquiv n).injective
    (natural ι k n x x g z)

end Monodromy.Projective.PU.Hopf
