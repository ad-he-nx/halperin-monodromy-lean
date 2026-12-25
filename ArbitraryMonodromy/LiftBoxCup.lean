module

public import ArbitraryMonodromy.LiftBoxFaces

@[expose] public section

/-! The signed product comparison at a top simplex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData
variable {r q j : ℕ} {V W U : ModuleCat.{u} k}
variable {S : Simplex X t}
    {x : Lift π S a → V} {y : Lift π S b → W}

variable {u : Lift π S q → V} {v : Lift π S j → W}
    {X₀ : Lift π S (p+q) → V} {Y₀ : Lift π S (r+j) → W}

lemma front_change (hf : FaceIso π V) (e : p+r=t) (hu : d π S V q u = 0)
    (hx : RelExact (subC π S (front e) V (p+q) X₀ -
      baseCup π _ V rfl (subC π S (front e) V q u))) :
    RelExact (subC π S (front e) V (p+q)
      (rightFaceCup π S V (front e) (show q+p=p+q by omega) u - (-1:k)^(q*p) • X₀)) := by
  rw [map_sub,map_smul,sub_rightFaceCup (front_inj e)]
  have he := rightCup_commute hf rfl (restricted_cocycle (front e) hu)
  have he' := hx.smul (-((-1:k)^(q*p)))
  rw [neg_smul,smul_sub,neg_sub] at he'
  exact he.trans he'

lemma swap_front (hf : FaceIso π V) (B : V →ₗ[k] W →ₗ[k] U)
    (e : p+r=t) (g : p+q+(r+j)=n)
    (hu : d π S V q u = 0) (hv : d π S W j v = 0)
    (hx : RelExact (subC π S (front e) V (p+q) X₀ -
      baseCup π _ V rfl (subC π S (front e) V q u)))
    (hy : RelExact (subC π S (back e) W (r+j) Y₀ -
      baseCup π _ W rfl (subC π S (back e) W j v))) :
    RelExact (aw π S B g
      (rightFaceCup π S V (front e) (show q+p=p+q by omega) u)
      (faceCup π S W (back e) rfl v) - (-1:k)^(q*p) • aw π S B g X₀ Y₀) := by
  have H := aw_exact_left e B g (front_change hf e hu hx)
    (closed_of_exact hy (baseCup_closed rfl (restricted_cocycle (back e) hv)))
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply] at H
  have hr : RelClosed (subC π S (front e) V (p+q)
      (rightFaceCup π S V (front e) (show q+p=p+q by omega) u)) := by
    rw [sub_rightFaceCup (front_inj e)]
    exact rightCup_closed _ (restricted_cocycle (front e) hu)
  have hh : RelExact (subC π S (back e) W (r+j)
      (Y₀ - faceCup π S W (back e) rfl v)) := by
    rw [map_sub,sub_leftFaceCup (back_inj e)]
    exact hy
  have G := (aw_exact_right e B g hr hh).smul (-1)
  rw [map_sub,neg_one_smul,neg_sub] at G
  exact G.trans H

lemma aw_baseCup' (B : V →ₗ[k] W →ₗ[k] U) (f : t+q=n) (u : Lift π S q → V) (v : Lift π S j → W) :
    aw π S B (show n+j=t+(q+j) by omega) (baseCup π S V f u) v =
    baseCup π S U rfl (aw π S B rfl u v) := by
  subst n
  exact aw_baseCup B u v

/-- Fibre degree q passes the base degree r. The proof uses the
relative Leibniz rule twice and the two orders of the fundamental cochain. -/
theorem signed_cup (hf : FaceIso π V) (B : V →ₗ[k] W →ₗ[k] U)
    (e : p+r=t) (hu : d π S V q u = 0) (hv : d π S W j v = 0)
    (hx : RelExact (subC π S (front e) V (p+q) X₀ -
      baseCup π _ V rfl (subC π S (front e) V q u)))
    (hy : RelExact (subC π S (back e) W (r+j) Y₀ -
      baseCup π _ W rfl (subC π S (back e) W j v))) :
    RelExact (aw π S B (show p+q+(r+j)=t+(q+j) by omega) X₀ Y₀ -
      (-1:k)^(q*r) • baseCup π S U rfl (aw π S B rfl u v)) := by
  have H := (swap_front hf B e (show p+q+(r+j)=t+(q+j) by omega) hu hv hx hy).smul (-1)
  rw [neg_one_smul,neg_sub,aw_rightFaceCup] at H
  have D := (rightCup_commute hf (show t+q=q+t by omega) hu).aw_abs B
    (show (q+t)+j=t+(q+j) by omega) hv
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,aw_baseCup'] at D
  have E := (H.trans D).smul ((-1:k)^(q*p))
  rw [smul_sub,sign_twice] at E
  have ident : ∀ z : Lift π S (t+(q+j)) → U,
      (-1:k)^(q*p) • (-1:k)^(q*t) • z = (-1:k)^(q*r) • z := by
    intro z
    subst t
    rw [Nat.mul_add,pow_add,mul_smul,sign_twice]
  rw [ident] at E
  exact E

end Lift

end Monodromy.Singular
