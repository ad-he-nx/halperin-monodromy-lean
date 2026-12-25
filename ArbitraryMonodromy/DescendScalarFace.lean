module

public import ArbitraryMonodromy.DescendCalculation
public import ArbitraryMonodromy.ScalarRestriction

@[expose] public section

/-! The fibre model and its finite-dimensionality are unnecessary for
the scalar row calculation. The restriction to each face is a cohomology
isomorphism for all coefficient spaces by the lifting theorem itself. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems LocalSystems.SimplexData CategoryTheory Bundle
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} (h : SerreLifting π) {p m q : ℕ}

include h in
theorem sub_bijective (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (V : ModuleCat.{u} k) (n : ℕ) : Function.Bijective (Lift.subH π s f V n) := by
  let t := first m
  let g := onDelta f
  let r := restrictAlong π s g
  let i := Fib.incl π (s.comp g) t rfl
  let j := Fib.incl π s (g t) rfl
  have bi : Function.Bijective (induce V i n) := h.simplex V (s.comp g) t n
  have bj : Function.Bijective (induce V j n) := h.simplex V s (g t) n
  have be : (induce V i n).comp (induce V r n) = induce V j n :=
    (induce_comp V r i n).symm
  have br : Function.Bijective (induce V r n) := by
    refine ⟨fun x y e => bj.injective ?_,fun y => ?_⟩
    · rw [← be,LinearMap.comp_apply,LinearMap.comp_apply,e]
    · obtain ⟨x,hx⟩ := bj.surjective (induce V i n y)
      exact ⟨x,bi.injective ((LinearMap.congr_fun be x).trans hx)⟩
  let ha := h.agreement k
  have e : Lift.subH π s f V n = ((Lift.restrict π (s.comp g) V n).comp (induce V r n)).comp
      (ha.equiv s V n).symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (ha.equiv s V n).surjective x
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact Lift.restrict_subH π s f V n x
  rw [e]
  exact ((ha.restrict _ V n).comp br).comp (ha.equiv s V n).symm.bijective

include h in
theorem shift (k : Type u) [Field k] : Lift.Shift k π :=
  Lift.shift_of_faces (fun V => fun s i _ n => h.sub_bijective s (omitAt _ i) V n)

variable [SimplyConnectedSpace X] (b : X)

def toBase (k : Type u) [Field k] (s : Simplex X p) (q : ℕ) :
    Lift.H π s (ModuleCat.of k k) q ≃ₗ[k] H k (fibre π b) q :=
  ((h.agreement k).equiv s _ q).symm.trans
    ((LinearEquiv.ofBijective _ (h.simplex (ModuleCat.of k k) s (first p) q)).trans
      ((h.condition k).move (LocalSystems.path b ⟨s (first p)⟩).inv q))

lemma toBase_restrict (s : Simplex X p) (q : ℕ) (u : H k (Over π s) q) :
    h.toBase b k s q (Lift.restrict π s _ q u) =
      (h.condition k).move (LocalSystems.path b ⟨s (first p)⟩).inv q
        (mapH k (incl π s (first p) rfl) q u) := by
  change h.toBase b k s q ((h.agreement k).equiv s _ q u) = _
  rw [toBase,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma toBase_face (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : Lift.H π s (ModuleCat.of k k) q) :
    h.toBase b k (s.comp (onDelta f)) q (Lift.subH π s f _ q u) = h.toBase b k s q u := by
  obtain ⟨a,rfl⟩ := (h.lift _ s q).surjective u
  rw [Lift.restrict_subH,toBase_restrict,toBase_restrict]
  let g := onDelta f
  let i := incl π (s.comp g) (first m) rfl
  let r := restrictAlong π s g
  have he : mapH k i q (mapH k r q a) = mapH k (incl π s (g (first m)) rfl) q a :=
    (LinearMap.congr_fun (induce_comp _ r i q) a).symm
  have hu : Subsingleton (FundamentalGroupoid.mk (s (first p)) ⟶ FundamentalGroupoid.mk b) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient _ _))
  have hv : (LocalSystems.path b ⟨s (first p)⟩).inv =
      edge s (first p) (g (first m)) ≫ (LocalSystems.path b ⟨s (g (first m))⟩).inv :=
    hu.elim _ _
  rw [hv,(h.condition k).move_comp,move_edge]
  exact congrArg ((h.condition k).move _ q) he

end Monodromy.Singular.Fib.SerreLifting
