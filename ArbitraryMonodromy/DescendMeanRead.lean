module

public import ArbitraryMonodromy.DescendMeanAction

@[expose] public section

/-! Means commute with transport and therefore with evaluation on
the relative cohomology rows. -/

noncomputable section
namespace Monodromy.Singular.LoopOps.Mean
open Finset Fib Fib.SerreLifting CategoryTheory Fib.RelativeRead
variable {k G : Type} [Field k] [Group G] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {π : C(Y,X)} {n p q : ℕ} (m : Mean k G)
    (F : G → OverEnd π) (h : SerreLifting π)

lemma move (u : Condition k π) {a b : FundamentalGroupoid X} (f : a ⟶ b)
    (x : G → H k (fibre π a.as) n) :
    u.move f n (m.onH x) = m.onH (fun g => u.move f n (x g)) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient a.as b.as from f)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = f at hp
  subst f
  change u.transport p n (m.onH x) = m.onH (fun g => u.transport p n (x g))
  choose y hy using fun g => (u.line_at p.toContinuousMap 0 p.source n).surjective (x g)
  change ∀ g, mapH k (incl π p.toContinuousMap 0 p.source) n (y g) = x g at hy
  rw [←funext hy,←m.onH_map,u.transport_restrict,m.onH_map]
  exact congrArg m.onH (funext fun g => (u.transport_restrict p (y g)).symm)

lemma read_action [PathConnectedSpace X] (b : X) (x : (T k π).E 1 (p,q)) (s : Simplex X p) :
    read h b k p q ((m.action F).onE 1 _ x) s =
      m.onH (fun g => mapH k ((F g).vert b) q (read h b k p q x s)) := by
  obtain ⟨y,e⟩ := (h.lift (ModuleCat.of k k) s q).surjective
    ((h.shift k).extract (Scalar.L k X) s q x)
  rw [RelativeRead.read_apply,m.extract F h s x y e.symm,RelativeRead.toBase_restrict,m.onH_map,m.move]
  apply congrArg m.onH
  funext g
  rw [RelativeRead.read_apply,←e,RelativeRead.toBase_restrict,(F g).act_restrict,(F g).move]

end Monodromy.Singular.LoopOps.Mean
