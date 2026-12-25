module

public import ArbitraryMonodromy.RationalLift
public import ArbitraryMonodromy.CylinderCone

@[expose] public section

/-! A null homotopy through the last degree of vanishing cohomology. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {A C : DGA ℚ} {n : ℕ}

namespace Cone
variable (q : A.Cone)

lemma solve_pos (h : Subsingleton (A.H (n+1)))
    (x : q.A.obj (n+1+1)) (hx : q.A.d _ x = 0)
    (y : A.obj (n+1)) (hy : A.d _ y = q.res.map _ x) :
    ∃ b, q.A.d _ b = x ∧ q.res.map _ b = y := by
  let a := q.contract.h (n+1) x
  have ha : q.A.d _ a = x := by
    have := q.contract.succ (n+1) x
    rw [hx,map_zero,add_zero] at this
    exact this
  let z : A.Z (n+1) := ⟨y - q.res.map _ a,by
    change A.d _ (y - _) = 0
    rw [map_sub,hy,←q.res.map_d,ha,sub_self]⟩
  obtain ⟨w,hw⟩ := (A.zero_iff z).mp (h.elim _ _)
  obtain ⟨u,rfl⟩ := q.onto n w
  refine ⟨a + q.A.d n u,by rw [map_add,ha,q.A.dd,add_zero],?_⟩
  change A.d _ (q.res.map n u) = y - q.res.map _ a at hw
  rw [map_add,q.res.map_d,hw,add_sub_cancel]

lemma solve_vec (h : Subsingleton (A.H (n+1)))
    {V : Type} [AddCommGroup V] [Module ℚ V] (x : V →ₗ[ℚ] q.A.obj (n+1+1))
    (hx : ∀ v, q.A.d _ (x v) = 0) (y : V →ₗ[ℚ] A.obj (n+1))
    (hy : ∀ v, A.d _ (y v) = q.res.map _ (x v)) :
    ∃ b : V →ₗ[ℚ] q.A.obj (n+1), (∀ v, q.A.d _ (b v) = x v) ∧
        (∀ v, q.res.map _ (b v) = y v) := by
  let e := Module.Free.chooseBasis ℚ V
  choose t ht he using fun a => q.solve_pos h _ (hx (e a)) _ (hy (e a))
  have hd : (q.A.d _).comp (e.constr ℚ t) = x := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,ht]
  have hv : (q.res.map _).comp (e.constr ℚ t) = y := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,he]
  exact ⟨e.constr ℚ t,DFunLike.congr_fun hd,DFunLike.congr_fun hv⟩

lemma lift_extension (h : Subsingleton (A.H (n+1))) (G : C.Generators (n+1))
    (f : G.adjoin.Hom A) (a : C.Hom q.A)
    (ha : ∀ i x, q.res.map i (a.map i x) = f.map i (G.incl.map i x)) :
    ∃ g : G.adjoin.Hom q.A, ∀ i x, q.res.map i (g.map i x) = f.map i x := by
  obtain ⟨u,hu,he⟩ := q.solve_vec h ((a.map _).comp G.δ)
    (by intro v; rw [LinearMap.comp_apply,←a.map_d,G.closed,map_zero])
    ((f.map _).comp G.generator)
    (by intro v; rw [LinearMap.comp_apply,←f.map_d,G.generator_d,LinearMap.comp_apply,ha])
  let t : G.Test := ⟨q.A,a,u,hu⟩
  refine ⟨t.lift,?_⟩
  intro i x
  induction i,x using G.induction with
  | base i x => exact ha i x
  | gen v => exact he v
  | add i x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,map_smul,hx]
  | mul i j l e x y hx hy => rw [t.lift.map_mul,q.res.map_mul,f.map_mul,hx,hy]

end Cone

namespace Minimal

lemma lift_lower (C A : DGA ℚ) (hc : C.unit ≠ 0) (n : ℕ)
    (h : ∀ i, 2 ≤ i → i ≤ n+1 → Subsingleton (A.H i))
    (f : (model C n).Hom A) : ∃ L : (model C n).Hom (Cylinder.cone A).A,
      ∀ i x, (Cylinder.cone A).res.map i (L.map i x) = f.map i x := by
  induction n with
  | zero =>
    refine ⟨initialModel (T := (Cylinder.cone A).A) C hc,?_⟩
    intro i x
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := (reduced C 0).degreeZero x
      rw [map_smul,Hom.map_unit,map_smul,Hom.map_unit,map_smul,Hom.map_unit]
    | succ i =>
      have hx : x = 0 := C.seed_pos (by omega) x
      rw [hx,map_zero,map_zero,map_zero]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi hi' => h i hi (by omega)) (f.comp (edge C n))
    exact (Cylinder.cone A).lift_extension (h (n+2) (by omega) (by omega)) (generators C n) f a ha

end Minimal

end Monodromy.PL.DGA

