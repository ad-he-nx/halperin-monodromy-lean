module

public import ArbitraryMonodromy.DescendMeanCohomology

@[expose] public section

/-! Filtered mean of a family of endomorphisms over the base, and
its action on the first page under evaluation on simplices. -/

noncomputable section
namespace Monodromy.Singular.LoopOps.Mean
open Finset Fib Fib.SerreLifting CategoryTheory
open LocalSystems.SimplexData (omitAt)
open Fib.RelativeRead
variable {k G : Type} [Field k] [Group G] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {π : C(Y,X)} {n p q : ℕ} (m : Mean k G)
    (F : G → OverEnd π) (h : SerreLifting π)

def action : Filtered.Hom (T k π) (T k π) where
  map := {
    toFun x j s := m.map (fun g => x j ((F g).f.comp s))
    map_add' x y := funext fun j => funext fun s =>
      map_add m.map (fun g => x j ((F g).f.comp s)) (fun g => y j ((F g).f.comp s))
    map_smul' c x := funext fun j => funext fun s =>
      map_smul m.map c (fun g => x j ((F g).f.comp s)) }
  comm x := by
    funext j
    cases j with
    | zero => exact funext fun _ => m.constant 0
    | succ n =>
      let y : G → Scalar.co k Y n := fun g => Scalar.res (F g).f (x n)
      change m.each (fun g => Scalar.res (F g).f (Scalar.d (show Scalar.co k Y n from x n))) =
        Scalar.d (m.each y)
      rw [m.diff]
      exact congrArg m.each (funext fun g => (Scalar.d_res _ _).symm)
  filt {p n x} hx := by
    intro i
    have H (g : G) := (mem_F π).mp (((F g).action k).filt hx) i
    constructor
    · intro s d hd hs
      exact (congrArg m.map (funext fun g => (H g).1 s d hd hs)).trans (m.constant 0)
    · intro e
      exact funext fun s => (congrArg m.map (funext fun g => congrFun ((H g).2 e) s)).trans
        (m.constant 0)

lemma exact {s : Simplex X p} (x : G → Lift π s n → k)
    (hx : ∀ g, Lift.RelExact (V := ModuleCat.of k k) (x g)) :
    Lift.RelExact (V := ModuleCat.of k k) (m.each x) := by
  cases n with
  | zero =>
    exact funext fun a => (congrArg m.map (funext fun g => congrFun (hx g) a)).trans (m.constant 0)
  | succ n =>
    choose y hy he using hx
    refine ⟨m.each y,fun a e => (congrArg m.map (funext fun g => hy g a e)).trans
      (m.constant 0),?_⟩
    funext a
    rw [Lift.d_apply]
    have hv (g : G) : x g a = ∑ i ∈ range (n+2), (-1:k)^i •
        y g (a.face (omitAt n i)) := (congrFun (he g) a).symm.trans (Lift.d_apply _ _)
    exact (m.sum_smul (fun i g => y g (a.face (omitAt n i))) (n+2)).symm.trans
      (congrArg m.map (funext hv)).symm

lemma extract (s : Simplex X p) (x : (T k π).E 1 (p,q))
    (y : H k (Over π s) q) (e : (h.shift k).extract (Scalar.L k X) s q x =
      Lift.restrict π s (ModuleCat.of k k) q y) :
    (h.shift k).extract (Scalar.L k X) s q ((m.action F).onE 1 _ x) =
      Lift.restrict π s (ModuleCat.of k k) q
        (m.onH (fun g => mapH k ((F g).top s) q y)) := by
  let V := ModuleCat.of k k
  let L := Scalar.L k X
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨t,rfl⟩ := (Singular.D k _).onto q (Singular.constant _ V) y
  let u := Lift.restrictCycles π s V q t
  let v := fun g => Scalar.pull ((F g).top s) t
  have he := ((h.shift k).extract_spec s z u).mp e
  let w : (T k π).Z 1 (p,q) := ⟨_,(m.action F).map_Z _ _ z⟩
  let a : Lift π s (p+q) → k := Lift.Shift.observed s z
  let c : Lift π s q → k := u.val
  change _ = Lift.restrict π s V q (m.onH (fun g => Scalar.cls (v g)))
  rw [m.onH_cls]
  apply ((h.shift k).extract_spec s w (Lift.restrictCycles π s V q (m.cycles v))).mpr
  let r := a - Lift.baseCup π s V (show p+q=p+q from rfl) c
  have hr := m.exact (fun g => r ∘ (F g).push) (fun g => (F g).exact_push he)
  change Lift.RelExact (V := V)
    (m.each (fun g => a ∘ (F g).push) - Lift.baseCup π s V rfl
      (m.each (fun g => c ∘ (F g).push)))
  convert hr using 1
  funext b
  have hi (g : G) := congrFun ((F g).inflate_push (s := s) c) b
  have h₁ : ∀ g, (r ∘ (F g).push) b =
      a ((F g).push b) - Lift.baseCup π s V rfl (c ∘ (F g).push) b :=
    fun g => congrArg (a ((F g).push b) - ·) (hi g).symm
  simp only [Pi.sub_apply,each,h₁,Lift.baseCup_apply]
  split
  · exact (map_sub m.map (fun g => a ((F g).push b)) (fun g => c ((F g).push (b.face (LocalSystems.SimplexData.back (show p+q=p+q from rfl)))))).symm
  · simp only [sub_zero,Function.comp_apply]

end Monodromy.Singular.LoopOps.Mean
