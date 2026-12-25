module

public import ArbitraryMonodromy.RationalObstruction

@[expose] public section

/-! Correcting the second endpoint by a lifted primitive and extending on a basis. -/

noncomputable section
namespace Monodromy.PL.Hopf
open DGA DGA.Minimal DGA.Pairing Singular.Sphere
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {m n : ℕ}
    (f g : AlgebraMap X n) (eq : functional f = functional g)
local notation "C" => rationalForms X
local notation "P" => pathAlgebra n
local notation "A" => rationalForms (S n)

structure Partial (otherMap : AlgebraMap X n) (m : ℕ) extends Up C (ev n 0) f m where
  other : ∀ i x, (ev n 1).map i (toUp.g.map i x) = otherMap.map i ((inclusion C m).map i x)

def base : Partial f g 0 where
  toUp := start C (rational_connected X).unit_ne (ev n 0) f
  other := (start C (rational_connected X).unit_ne (ev n 1) g).comm

include eq in
lemma extension_vector (a : Partial f g m) (v : (generators C m).V) :
    ∃ z, (P).d (m+2) z = a.g.map _ ((generators C m).δ v) ∧
      (ev n 0).map _ z = f.map _ (generator C m v) ∧
      (ev n 1).map _ z = g.map _ (generator C m v) := by
  obtain ⟨b,hb⟩ := Up.next C _ (endpoint_quasiIso _ _) (endpoint_onto _ _) f a.toUp
  have he (i : ℕ) (x : (model C m).obj i) :
      (ev n 1).map i (b.g.map i ((edge C m).map i x)) =
        g.map i ((inclusion C m).map i x) := by rw [hb]; exact a.other _ _
  obtain ⟨c,hc⟩ := extension_exact f g eq b he v
  obtain ⟨t,ht,ht'⟩ := endpoints _ (m+1) c
  let G := generators C m
  let z := b.g.map (m+2) (G.generator v)
  have hz : (P).d (m+2) z = a.g.map _ (G.δ v) := by
    unfold z
    erw [←b.g.map_d,G.generator_d]
    exact hb _ _
  refine ⟨z + (P).d (m+1) t,?_,?_,?_⟩
  · rw [map_add,DGA.dd,add_zero,hz]
  · rw [map_add,Hom.map_d,ht,map_zero,add_zero]
    exact b.comm _ (G.generator v)
  · rw [map_add,Hom.map_d,ht',hc]
    exact add_sub_cancel _ _

include eq in
lemma extension_linear (a : Partial f g m) :
    ∃ u : (generators C m).V →ₗ[ℚ] (P).obj (m+2),
      (∀ v, (P).d (m+2) (u v) = a.g.map _ ((generators C m).δ v)) ∧
      (∀ v, (ev n 0).map _ (u v) = f.map _ (generator C m v)) ∧
      (∀ v, (ev n 1).map _ (u v) = g.map _ (generator C m v)) := by
  let E := Module.Free.chooseBasis ℚ (generators C m).V
  choose z hz ht ht' using fun j => extension_vector f g eq a (E j)
  let u := E.constr ℚ z
  have hd : ((P).d (m+2)).comp u = (a.g.map _).comp (generators C m).δ := by
    apply E.ext
    intro j
    unfold u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Module.Basis.constr_basis]
    exact hz j
  have he (t : I) (l : AlgebraMap X n)
      (h : ∀ j, (ev n t).map _ (z j) = l.map _ (generator C m (E j))) :
      ((ev n t).map _).comp u = (l.map _).comp (generator C m) := by
    apply E.ext
    intro j
    unfold u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Module.Basis.constr_basis,h]
  exact ⟨u,DFunLike.congr_fun hd,DFunLike.congr_fun (he 0 f ht),DFunLike.congr_fun (he 1 g ht')⟩

omit [SimplyConnectedSpace X] in
lemma all_generators (l : AlgebraMap X n) (t : I) (a : (model C m).Hom P)
    (h : ∀ i x, (ev n t).map i (a.map i x) = l.map i ((inclusion C m).map i x))
    (b : (generators C m).adjoin.Hom P)
    (low : ∀ i x, b.map i ((generators C m).incl.map i x) = a.map i x)
    (high : ∀ v, (ev n t).map _ (b.map _ ((generators C m).generator v)) =
      l.map _ (generator C m v)) :
    ∀ i x, (ev n t).map i (b.map i x) = (show (generators C m).adjoin.Hom A from l.comp (inclusion C (m+1))).map i x := by
  let d : (generators C m).adjoin.Hom A := l.comp (inclusion C (m+1))
  change ∀ i x, (ev n t).map i (b.map i x) = d.map i x
  intro i x
  induction i,x using (generators C m).induction with
  | base i x =>
    rw [low,h]
    exact congrArg (l.map i) (inclusion_edge C m i x).symm
  | gen v => exact high _
  | add i x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,map_smul,hx]
  | mul i j k e x y hx hy => rw [b.map_mul,Hom.map_mul,d.map_mul,hx,hy]

include eq in
lemma next (a : Partial f g m) :
    ∃ b : Partial f g (m+1), ∀ i x, b.g.map i ((edge C m).map i x) = a.g.map i x := by
  obtain ⟨u,hd,h0,h1⟩ := extension_linear f g eq a
  let T : (generators C m).Test := ⟨P,a.g,u,hd⟩
  exact ⟨⟨⟨T.lift,all_generators f 0 a.g a.comm T.lift (fun _ _ => rfl) h0⟩,
    all_generators g 1 a.g a.other T.lift (fun _ _ => rfl) h1⟩,fun _ _ => rfl⟩

end Monodromy.PL.Hopf

