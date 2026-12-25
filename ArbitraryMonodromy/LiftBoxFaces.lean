module

public import ArbitraryMonodromy.LiftBoxExact
public import ArbitraryMonodromy.FilteredAW

@[expose] public section

/-! Restrict the two orders of multiplication by a base face to that face. -/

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
variable {S : Simplex X t} {e : p+r=t} {h : a+b=n}
    {x : Lift π S a → V} {y : Lift π S b → W}

lemma RelExact.aw_abs (hx : RelExact x) (B : V →ₗ[k] W →ₗ[k] U)
    (h : a+b=n) (hy : d π S W b y = 0) : RelExact (aw π S B h x y) := by
  cases a with
  | zero =>
    rw [RelExact] at hx
    rw [hx,map_zero,LinearMap.zero_apply]
    exact relExact_zero _ _ _ _
  | succ a =>
    obtain ⟨z,hz,rfl⟩ := hx
    obtain rfl : a+b+1=n := by omega
    refine ⟨aw π S B rfl z y,?_,?_⟩
    · intro u hu
      rw [aw_apply,hz _ (fun h => hu (fun i => by
        obtain ⟨v,hv⟩ := h i
        exact ⟨_,hv⟩)),map_zero,LinearMap.zero_apply]
    · rw [d_aw,hy,map_zero,smul_zero,add_zero]

lemma cancel_comp {f : Fin (p+1) →o Fin (t+1)} (hf : Function.Injective f)
    (g : Fin (p+1) →o Fin (p+1)) :
    f.comp g = f ↔ g = OrderHom.id :=
  ⟨fun h => OrderHom.ext _ _ (funext fun i => hf (DFunLike.congr_fun h i)),by rintro rfl; rfl⟩

lemma sub_rightFaceCup {f : Fin (p+1) →o Fin (t+1)} (hf : Function.Injective f)
    (h : a+p=n) (x : Lift π S a → V) :
    subC π S f V n (rightFaceCup π S V f h x) =
      rightCup π (S.comp (onDelta f)) V h (subC π S f V a x) := by
  classical
  funext z
  change rightFaceCup π S V f h x (sub f z) = _
  rw [rightFaceCup_apply,rightCup_apply]
  have he : (sub f z).θ.comp (back h) = f ↔ z.θ.comp (back h) = OrderHom.id :=
    cancel_comp hf (z.θ.comp (back h))
  simp only [he]
  rfl

lemma sub_leftFaceCup {f : Fin (p+1) →o Fin (t+1)} (hf : Function.Injective f)
    (h : p+a=n) (x : Lift π S a → V) :
    subC π S f V n (faceCup π S V f h x) =
      baseCup π (S.comp (onDelta f)) V h (subC π S f V a x) := by
  classical
  funext z
  change faceCup π S V f h x (sub f z) = _
  rw [faceCup_apply,baseCup_apply]
  have he : (sub f z).θ.comp (front h) = f ↔ z.θ.comp (front h) = OrderHom.id :=
    cancel_comp hf (z.θ.comp (front h))
  simp only [he]
  rfl

lemma RelExact.closed {z : Lift π S n → V} (h : RelExact z) : RelClosed z := by
  cases n with
  | zero =>
    rw [RelExact] at h
    rw [h]
    exact ⟨rel_zero _ _ _ _,map_zero _⟩
  | succ n =>
    obtain ⟨u,hu,rfl⟩ := h
    exact ⟨hu.d_mem,d_d u⟩

lemma closed_of_exact {z w : Lift π S n → V} (h : RelExact (z-w)) (hw : RelClosed w) :
    RelClosed z := by
  obtain ⟨hr,hd⟩ := h.closed
  rw [map_sub,hw.2,sub_zero] at hd
  refine ⟨fun a ha => ?_,hd⟩
  have := hr a ha
  rwa [Pi.sub_apply,hw.1 a ha,sub_zero] at this

lemma restricted_cocycle (f : Fin (m+1) →o Fin (t+1)) (hx : d π S V a x = 0) :
    d π (S.comp (onDelta f)) V a (subC π S f V a x) = 0 := by
  rw [← sub_d,hx,map_zero]

end Lift

end Monodromy.Singular
