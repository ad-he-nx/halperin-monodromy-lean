module

public import ArbitraryMonodromy.FilteredMinimalCycles

@[expose] public section

/-! Lifting maps on free generator extensions against surjective
quasi-isomorphisms. The lifting problem for a whole vector space
of generators is solved linearly, without a finite-type assumption. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B C : DGA k} {i j l n : ℕ}

namespace Hom
variable (q : B.Hom C)

def Onto : Prop := ∀ n, Function.Surjective (q.map n)

lemma solve (hq : q.QuasiIso) (s : q.Onto) (x : B.obj (n+1)) (hx : B.d (n+1) x = 0)
    (y : C.obj n) (hy : C.d n y = q.map (n+1) x) :
    ∃ b, B.d n b = x ∧ q.map n b = y := by
  obtain ⟨u,rfl⟩ := q.exact_of_image hq x hx y hy
  have hc : C.d n (y - q.map n u) = 0 := by rw [map_sub,← q.map_d,hy,sub_self]
  obtain ⟨v,hv,he⟩ := q.cycles_onto hq (fun _ _ => s _) _ hc
  exact ⟨u+v,by rw [map_add,hv,add_zero],by rw [map_add,he,add_sub_cancel]⟩

lemma solve_linear (hq : q.QuasiIso) (s : q.Onto)
    {V : Type} [AddCommGroup V] [Module k V] (x : V →ₗ[k] B.obj (n+1))
    (hx : ∀ v, B.d (n+1) (x v) = 0) (y : V →ₗ[k] C.obj n)
    (hy : ∀ v, C.d n (y v) = q.map (n+1) (x v)) :
    ∃ b : V →ₗ[k] B.obj n, (∀ v, B.d n (b v) = x v) ∧ (∀ v, q.map n (b v) = y v) := by
  let e := Module.Free.chooseBasis k V
  choose t ht he using fun a => q.solve hq s _ (hx (e a)) _ (hy (e a))
  have hd : (B.d n).comp (e.constr k t) = x := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,ht]
  have hv : (q.map n).comp (e.constr k t) = y := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,he]
  exact ⟨e.constr k t,DFunLike.congr_fun hd,DFunLike.congr_fun hv⟩

end Hom

def Cofibrant (A : DGA k) : Prop :=
  ∀ {B C : DGA k} (q : B.Hom C), q.QuasiIso → q.Onto → ∀ f : A.Hom C,
    ∃ g : A.Hom B, ∀ i x, q.map i (g.map i x) = f.map i x

namespace Generators
variable (G : A.Generators n) (q : B.Hom C)

theorem lift_extension (hq : q.QuasiIso) (s : q.Onto) (f : G.adjoin.Hom C)
    (a : A.Hom B) (ha : ∀ i x, q.map i (a.map i x) = f.map i (G.incl.map i x)) :
    ∃ g : G.adjoin.Hom B, (∀ i x, q.map i (g.map i x) = f.map i x) ∧
      (∀ i x, g.map i (G.incl.map i x) = a.map i x) := by
  obtain ⟨u,hu,he⟩ := q.solve_linear hq s ((a.map (n+1)).comp G.δ)
    (by intro v; rw [LinearMap.comp_apply,← a.map_d,G.closed,map_zero])
    ((f.map n).comp G.generator)
    (by intro v; rw [LinearMap.comp_apply,← f.map_d,G.generator_d,LinearMap.comp_apply,ha])
  let t : G.Test := ⟨B,a,u,hu⟩
  refine ⟨t.lift,?_,fun _ _ => rfl⟩
  intro i x
  induction i,x using G.induction with
  | base i x => exact ha i x
  | gen v => exact he v
  | add i x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,map_smul,hx]
  | mul i j l e x y hx hy => rw [t.lift.map_mul,q.map_mul,f.map_mul,hx,hy]

theorem cofibrant (h : A.Cofibrant) : G.adjoin.Cofibrant := by
  intro B C q hq s f
  obtain ⟨a,ha⟩ := h q hq s (f.comp G.incl)
  obtain ⟨g,hg,_⟩ := G.lift_extension q hq s f a ha
  exact ⟨g,hg⟩

end Generators
end Monodromy.PL.DGA
