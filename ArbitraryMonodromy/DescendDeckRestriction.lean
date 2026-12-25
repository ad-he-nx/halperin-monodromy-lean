module

public import ArbitraryMonodromy.DescendDeckForms
public import ArbitraryMonodromy.DescendDeckFree

@[expose] public section

/-! If a commutative model of X is free with zero differential,
the subalgebra freely generated in degrees above one models the
universal cover of its singular simplicial set. -/

noncomputable section
namespace Monodromy.PL.Deck
open Bar
variable {X : Type} [TopologicalSpace X] {i j n : ℕ}
    {V : ℕ → ModuleCat.{0} ℚ} {F : DGA ℚ}
    (G : Free V F) (h : ∀ i x, F.d i x = 0)
    (f : F.Hom (rationalForms X)) (q : f.QuasiIso)

def read (n : ℕ) : F.obj n ≃ₗ[ℚ] Singular.H ℚ X n :=
  (classEquiv h n).trans ((f.equiv q n).trans (rational X n))

lemma read_mul (e : i+j=n) (x : F.obj i) (y : F.obj j) :
    read h f q n (F.mul i j n e x y) =
      Singular.Fib.scalarProduct e (read h f q i x) (read h f q j y) := by
  subst n
  change rational X _ (f.mapH _ (asClass h _ _)) = _
  rw [asClass_mul,f.mapH_cup,rational_cup]
  rfl

lemma read_products (n : ℕ) :
    Submodule.map (read h f q (n+1)).toLinearMap (Free.lowIdeal F (n+1)) =
      Singular.Deck.products X n := by
  rw [Free.lowIdeal,Submodule.map_span,Singular.Deck.products]
  apply congrArg (Submodule.span ℚ)
  ext z
  constructor
  · rintro ⟨_,⟨j,e,x,y,rfl⟩,rfl⟩
    obtain rfl : j = n := by omega
    exact ⟨_,_,(read_mul h f q e x y).symm⟩
  · rintro ⟨x,y,rfl⟩
    obtain ⟨a,rfl⟩ := (read h f q 1).surjective x
    obtain ⟨c,rfl⟩ := (read h f q n).surjective y
    exact ⟨_,⟨n,by omega,a,c,rfl⟩,read_mul h f q (by omega) a c⟩

variable [PathConnectedSpace X] {b : X}
    (hm : Singular.Deck.Mobile b) [FiniteDimensional ℚ (Singular.H ℚ X 1)]

def higherMap (b : X) (G : Free V F) (h : ∀ i x, F.d i x = 0)
    (f : F.Hom (rationalForms X)) : G.higher.Hom (forms b) :=
  (forget b).comp (f.comp (G.includeHigh h))

include hm G h f q

lemma restriction_iff (x : F.obj n) :
    (forget b).mapH n (f.mapH n (asClass h n x)) = 0 ↔ (G.restrict h).map n x = 0 := by
  cases n with
  | zero =>
    rw [map_eq_zero_iff _ (forget_zero_inj b),map_eq_zero_iff _ (q _).1,
      map_eq_zero_iff _ (asClass_bijective h 0).1,map_eq_zero_iff _ (G.restrict_zero_inj h)]
  | succ n =>
    rw [forget_kernel hm,← read_products h f q,G.kernel]
    change read h f q _ x ∈ _ ↔ _
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

theorem higher_quasi : (higherMap b G h f).QuasiIso := by
  intro n
  rw [higherMap,DGA.Hom.mapH_comp,DGA.Hom.mapH_comp]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (asClass_bijective G.higher_zero_d n).surjective x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,asClass_map G.higher_zero_d h,
      restriction_iff G h f q hm,G.section_eq] at hx
    rw [hx,map_zero]
  · intro y
    obtain ⟨v,rfl⟩ := forget_onto hm n y
    obtain ⟨z,rfl⟩ := (q n).2 v
    obtain ⟨x,rfl⟩ := (asClass_bijective h n).surjective z
    refine ⟨asClass G.higher_zero_d n ((G.restrict h).map n x),?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,asClass_map G.higher_zero_d h]
    apply sub_eq_zero.mp
    rw [←map_sub,←map_sub,←map_sub,restriction_iff G h f q hm,map_sub,G.section_eq,sub_self]

end Monodromy.PL.Deck
