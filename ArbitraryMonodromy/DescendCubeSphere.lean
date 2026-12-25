module

public import ArbitraryMonodromy.DescendCubeQuot

@[expose] public section

/-! The quotient identifies cubical loops with based sphere maps,
and relative homotopies descend to based homotopies. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open scoped unitInterval Topology

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

lemma factors (p : ↥(GenLoop (Fin (n+2)) X x)) :
    Function.FactorsThrough p.val (quot n) := by
  intro u v e
  rcases quot_eq e with rfl|⟨hu,hv⟩
  · rfl
  · exact (p.property _ hu).trans (p.property _ hv).symm

def sphereMap (p : ↥(GenLoop (Fin (n+2)) X x)) : C(S n,X) :=
  (quot_map n).lift p.val (factors p)

lemma sphereMap_apply (p : ↥(GenLoop (Fin (n+2)) X x)) (u : Box n) :
    sphereMap p (quot n u) = p u :=
  DFunLike.congr_fun ((quot_map n).lift_comp p.val (factors p)) u

lemma sphereMap_pt (p : ↥(GenLoop (Fin (n+2)) X x)) : sphereMap p (pt n) = x := by
  have h : (0 : Box n) ∈ Cube.boundary (Fin (n+2)) := ⟨0,.inl rfl⟩
  rw [←quot_boundary n _ h,sphereMap_apply]
  exact p.property _ h

lemma sphereMap_const (x : X) (n : ℕ) :
    sphereMap (x := x) (n := n) GenLoop.const = ContinuousMap.const _ x := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨u,rfl⟩ := quot_surjective n y
  rw [sphereMap_apply]
  rfl

def basedEquiv (x : X) (n : ℕ) :
    ↥(GenLoop (Fin (n+2)) X x) ≃ {f : C(S n,X) // f (pt n) = x} where
  toFun p := ⟨sphereMap p,sphereMap_pt p⟩
  invFun f := ⟨f.val.comp (quot n),fun u hu => by
    rw [ContinuousMap.comp_apply,quot_boundary _ _ hu,f.property]⟩
  left_inv p := GenLoop.ext _ _ (sphereMap_apply p)
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    obtain ⟨u,rfl⟩ := quot_surjective n y
    exact sphereMap_apply _ _

def product (n : ℕ) : C(I × Box n,I × S n) :=
  ⟨fun z => (z.1,quot n z.2),by fun_prop⟩

lemma product_quot (n : ℕ) : Topology.IsQuotientMap (product n) := by
  refine .of_surjective_continuous ?_ (product n).continuous
  rintro ⟨t,y⟩
  obtain ⟨u,rfl⟩ := quot_surjective n y
  exact ⟨(t,u),rfl⟩

lemma sphereMap_rel (p q : ↥(GenLoop (Fin (n+2)) X x)) (h : GenLoop.Homotopic p q) :
    (sphereMap p).HomotopicRel (sphereMap q) {pt n} := by
  obtain ⟨F⟩ := h
  have e : Function.FactorsThrough F.toContinuousMap (product n) := by
    rintro ⟨s,u⟩ ⟨t,v⟩ he
    obtain rfl : s = t := congrArg Prod.fst he
    rcases quot_eq (show quot n u = quot n v from congrArg Prod.snd he) with rfl|⟨hu,hv⟩
    · rfl
    · exact (F.eq_fst s hu).trans ((p.property _ hu).trans
        ((p.property _ hv).symm.trans (F.eq_fst s hv).symm))
  let G := (product_quot n).lift F.toContinuousMap e
  have he (t : I) (u : Box n) : G (t,quot n u) = F (t,u) :=
    DFunLike.congr_fun ((product_quot n).lift_comp F.toContinuousMap e) (t,u)
  refine ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro y
    obtain ⟨u,rfl⟩ := quot_surjective n y
    exact (he 0 u).trans ((F.map_zero_left u).trans (sphereMap_apply p u).symm)
  · intro y
    obtain ⟨u,rfl⟩ := quot_surjective n y
    exact (he 1 u).trans ((F.map_one_left u).trans (sphereMap_apply q u).symm)
  · intro t y hy
    obtain rfl : y = pt n := hy
    have hu : (0 : Box n) ∈ Cube.boundary (Fin (n+2)) := ⟨0,.inl rfl⟩
    change G (t,pt n) = _
    rw [←quot_boundary n _ hu,he,F.eq_fst t hu,sphereMap_apply]
    rfl

lemma sphereMap_homotopic (p q : ↥(GenLoop (Fin (n+2)) X x)) (h : GenLoop.Homotopic p q) :
    (sphereMap p).Homotopic (sphereMap q) :=
  ⟨(sphereMap_rel p q h).some.toHomotopy⟩

end Monodromy.Singular.Sphere
