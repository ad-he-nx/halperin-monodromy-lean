module

public import ArbitraryMonodromy.FilteredDeckSystem

@[expose] public section

/-! Any two presentations of the same simplex in the boundary of
a representable are related by a zigzag of proper factorizations. -/

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {p m n : ℕ}

structure Chart (θ : Ord m p) where
  q : ℕ
  lt : q < p
  f : Ord q p
  u : Ord m q
  eqn : f.comp u = θ

namespace Chart
variable {θ : Ord m p}

lemma injective_factor (x : Chart θ) :
    ∃ b : Chart θ, Function.Injective b.f ∧
      ∃ d : Ord x.q b.q, b.f.comp d = x.f ∧ d.comp x.u = b.u := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ x.lt).elim
  | succ p =>
    have ns : ¬ Function.Surjective x.f := by
      intro h
      have hh := Fintype.card_le_of_surjective _ h
      have := x.lt
      simp only [Fintype.card_fin] at hh
      omega
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨i,hi⟩ := ns
    obtain ⟨u,hu⟩ := Singular.missVertex x.f i hi
    have e : (omitAt p i).comp (u.comp x.u) = θ := by
      change ((omitAt p i).comp u).comp x.u = θ
      rw [hu,x.eqn]
    exact ⟨⟨p,by omega,omitAt p i,u.comp x.u,e⟩,(Standard.dropFace p i).injective,u,hu,rfl⟩

lemma section_factor (x y : Chart θ) (hx : Function.Injective x.f)
    (hy : Function.Surjective y.u) :
    ∃ d : Ord y.q x.q, x.f.comp d = y.f ∧ d.comp y.u = x.u := by
  obtain ⟨s,hs,_⟩ := Singular.ordinalSection hy 0
  have he : x.f.comp (x.u.comp s) = y.f := by
    change (x.f.comp x.u).comp s = y.f
    rw [x.eqn.trans y.eqn.symm]
    change y.f.comp (y.u.comp s) = y.f
    rw [hs]
    rfl
  refine ⟨x.u.comp s,he,?_⟩
  apply OrderHom.ext
  funext i
  apply hx
  exact DFunLike.congr_fun
    (show (x.f.comp (x.u.comp s)).comp y.u = x.f.comp x.u by rw [he,y.eqn,x.eqn]) i

lemma onto_factor (x : Chart θ) : ∃ t : Chart θ, Function.Surjective t.u := by
  obtain ⟨r,_,h,a,u,e⟩ := minimize (S:=standard p) (p:=m) θ
  have hr : r ≤ x.q := le_of_not_gt fun hh => h x.q hh x.f x.u x.eqn
  exact ⟨⟨r,lt_of_le_of_lt hr x.lt,a,u,e⟩,h.surj e⟩

theorem connected {V : Type} (z : Chart θ → V)
    (h : ∀ (x y : Chart θ) (d : Ord y.q x.q),
      x.f.comp d = y.f → d.comp y.u = x.u → z x = z y) (x y : Chart θ) : z x = z y := by
  obtain ⟨t,ht⟩ := x.onto_factor
  have each (c : Chart θ) : z c = z t := by
    obtain ⟨b,hb,d,hd,hu⟩ := c.injective_factor
    obtain ⟨d',hd',hu'⟩ := b.section_factor t hb ht
    exact (h b c d hd hu).symm.trans (h b t d' hd' hu')
  exact (each x).trans (each y).symm

end Chart
end Monodromy.PL.Bar
