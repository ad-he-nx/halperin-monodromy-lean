module

public import ArbitraryMonodromy.SullivanDeletion

@[expose] public section

/-! The deletion argument is invariant under isomorphisms of cochain
complexes. Only the first generator step needs to be transported. -/

noncomputable section
namespace Monodromy.Sullivan
universe u v
variable {k : Type u} [Field k] {A B D U V : Complex.{u,v} k} {t m n : ℤ}

structure Complex.Iso (D A : Complex.{u,v} k) where
  map (m : ℤ) : D.obj m ≃ₗ[k] A.obj m
  chain (m n : ℤ) (e : m+1=n) (x : D.obj m) :
    map n (D.d m n e x) = A.d m n e (map m x)

namespace Complex.Iso
variable (E : D.Iso A)

def refl (A : Complex.{u,v} k) : A.Iso A where
  map _ := LinearEquiv.refl _ _
  chain _ _ _ _ := rfl

def pullWords (R : Words A) : Words D where
  F m j := (R.F m j).comap (E.map m).toLinearMap
  large j := by
    obtain ⟨N,hN⟩ := R.large j
    exact ⟨N,fun n hn => by rw [hN n hn,Submodule.comap_top]⟩
  stop m := by
    obtain ⟨j,hj⟩ := R.stop m
    refine ⟨j,bot_unique ?_⟩
    intro x hx
    apply (E.map m).injective
    rw [show (E.map m) (0 : D.obj m) = 0 from map_zero _]
    change E.map m x ∈ R.F m j at hx
    rwa [hj,Submodule.mem_bot] at hx

def pull (F : V.Iso U) (G : Generator A B U t) : Generator D B V t where
  q m := (G.q m).comp (E.map m).toLinearMap
  incl m n e := (E.map n).symm.toLinearMap.comp ((G.incl m n e).comp (F.map m).toLinearMap)
  surj m := (G.surj m).comp (E.map m).surjective
  inj m n e := (E.map n).symm.injective.comp ((G.inj m n e).comp (F.map m).injective)
  exact m n e := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      change G.q n (E.map n ((E.map n).symm (G.incl m n e (F.map m y)))) = 0
      rw [LinearEquiv.apply_symm_apply,G.q_incl]
    intro x hx
    obtain ⟨u,hu⟩ := G.lift_ker e (x := E.map n x) hx
    exact ⟨(F.map m).symm u,by
      change (E.map n).symm (G.incl m n e (F.map m ((F.map m).symm u))) = x
      rw [LinearEquiv.apply_symm_apply,hu,LinearEquiv.symm_apply_apply]⟩
  chain m n e x := by
    change G.q n (E.map n (D.d m n e x)) = _
    rw [E.chain]
    exact G.chain m n e _
  leibniz m n e x := by
    apply (E.map (n+1)).injective
    rw [E.chain,map_smul]
    change A.d n (n+1) rfl (E.map n ((E.map n).symm (G.incl m n e (F.map m x)))) =
      (-1:k)^t.natAbs • E.map (n+1) ((E.map (n+1)).symm
        (G.incl (m+1) (n+1) _ (F.map (m+1) (V.d m (m+1) rfl x))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,F.chain,G.leibniz]

variable {ι : Type u} {I : Ideal (MvPolynomial ι k)} {a : ι}

def pullPart {G : Generator A B A t} (p : PolynomialPart G I a) :
    PolynomialPart (E.pull E G) I a where
  proj m := (p.proj m).comp (E.map m).toLinearMap
  boundary m n e x := by
    change p.proj n (E.map n (D.d m n e x)) = 0
    rw [E.chain,p.boundary]
  unit := (E.map 0).symm p.unit
  closed := by
    apply (E.map 1).injective
    rw [E.chain,LinearEquiv.apply_symm_apply,p.closed,map_zero]
  one := by
    change p.proj 0 (E.map 0 ((E.map 0).symm p.unit)) = 1
    rw [LinearEquiv.apply_symm_apply,p.one]
  variable_mul m n e x := by
    change p.proj n (E.map n ((E.map n).symm (G.incl m n e (E.map m x)))) = _
    rw [LinearEquiv.apply_symm_apply,p.variable_mul]
    rfl

theorem pullMinimal {G : Generator A B B t} {R : Words A} {S : Words B}
    (h : Minimal G R S) : Minimal (E.pull (refl B) G) (E.pullWords R) S where
  differential m j x hx := by
    change E.map (m+1) (D.d m (m+1) rfl x) ∈ R.F (m+1) (j+1)
    rw [E.chain]
    exact h.differential _ _ _ hx
  quotient m j := by
    rw [← h.quotient]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨E.map m x,hx,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(E.map m).symm x,?_,?_⟩
    · change E.map m ((E.map m).symm x) ∈ R.F m j
      rwa [LinearEquiv.apply_symm_apply]
    change G.q m (E.map m ((E.map m).symm x)) = G.q m x
    rw [LinearEquiv.apply_symm_apply]
  multiplication m n e j x hx := by
    change E.map n ((E.map n).symm (G.incl m n e x)) ∈ R.F n (j+1) at hx
    rw [LinearEquiv.apply_symm_apply] at hx
    exact h.multiplication m n e j x hx

include E in
theorem deletion (h : Deletion A I) : Deletion D I := by
  cases h with
  | done h => exact .done h
  | even G ht par p next => exact .even _ ht par (E.pullPart p) next
  | odd G ht par h next => exact .odd _ ht par (E.pullMinimal h) next

end Complex.Iso
end Monodromy.Sullivan
