module

public import ArbitraryMonodromy.FilteredTensorContract

@[expose] public section

/-! Any two natural, unit-preserving cochain maps on the tensor
product are naturally homotopic. This applies to the two composites
in the square for a product comparison. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
variable {A C B : Diagram k} {p q r n i j : ℕ}
namespace Tensor

variable (F G : Map A C B)

def Valid (p : ℕ) (H : HAt A C B p) : Prop :=
  ∀ i j n e x y, F.app p i j n e x y - G.app p i j n e x y = boundary H i j n e x y

def residual (H : HAt A C B p) : At A C B p :=
  fun i j n e => F.app p i j n e - G.app p i j n e - boundary H i j n e

lemma residual_apply (H : HAt A C B p) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    residual F G H i j n e x y =
      F.app p i j n e x y - G.app p i j n e x y - boundary H i j n e x y := rfl

lemma residual_unit (H : HAt A C B p) :
    residual F G H 0 0 0 rfl (A.unit p) (C.unit p) = 0 := by
  rw [residual_apply,F.unit,G.unit,boundary_unit,sub_self,sub_zero]

lemma residual_chain (H : HAt A C B p) : Chain (residual F G H) := by
  intro i j n e x y
  rw [residual_apply,residual_apply,residual_apply,map_sub,map_sub,F.chain,G.chain,
    boundary_chain,smul_sub,smul_sub]
  abel

lemma residual_face {H : HAt A C B p} {K : HAt A C B q} (hv : Valid F G q K)
    (hc : Compatible p q H K) (f : Face q p) (i j n : ℕ) (e : i+j=n)
    (x : A.obj p i) (y : C.obj p j) :
    B.res f n (residual F G H i j n e x y) = 0 := by
  rw [residual_apply,map_sub,map_sub,F.natural,G.natural,hv,boundary_natural hc,sub_self]

def adjust (L : Contract A p) (R : Contract C p) (H : HAt A C B p) : HAt A C B p :=
  plus H (lift L R (residual F G H))

lemma adjust_valid (L : Contract A p) (R : Contract C p) (H : HAt A C B p) :
    Valid F G p (adjust F G L R H) := by
  intro i j n e x y
  rw [adjust,boundary_add,boundary_lift L R _ (residual_chain F G H) (residual_unit F G H),
    residual_apply,add_sub_cancel]

lemma adjust_compatible (L : Contract A p) (R : Contract C p) {H : HAt A C B p}
    {K : HAt A C B q} (hv : Valid F G q K) (hc : Compatible p q H K) :
    Compatible p q (adjust F G L R H) K := by
  intro f i j n e x y
  rw [adjust,plus,LinearMap.add_apply,LinearMap.add_apply,map_add,hc f,
    lift_face L R _ f (residual_face F G hv hc f),add_zero]

lemma step_homotopy (L : ∀ p, Contract A p) (R : ∀ p, Contract C p) (h : Extend B) :
    Step (T:=HAt A C B) (Valid F G) Compatible := by
  intro p K v c
  have he (i j n : ℕ) (e : i+j=n+1) := bilinear_extension h p n
    (fun q hq f => ((K q hq i j n e).comp (A.res f i)).compl₂ (C.res f j))
    (by
      intro q hq f r hr g x y
      change B.res g n (K q hq i j n e (A.res f i x) (C.res f j y)) =
        K r _ i j n e (A.res (g.trans f) i x) (C.res (g.trans f) j y)
      rw [c q hq r hr g,A.res_comp,C.res_comp])
  choose H hh using he
  exact ⟨adjust F G (L p) (R p) H,adjust_valid _ _ _ _ _,fun q hq =>
    adjust_compatible _ _ _ _ (v _ hq) (fun f i j n e x y => hh i j n e q hq f x y)⟩

structure Homotopy where
  app (p : ℕ) : HAt A C B p
  valid (p : ℕ) : Valid F G p (app p)
  natural {p q : ℕ} (f : Face q p) (i j n : ℕ) (e : i+j=n+1) (x : A.obj p i) (y : C.obj p j) :
    B.res f n (app p i j n e x y) = app q i j n e (A.res f i x) (C.res f j y)

local instance (p : ℕ) : Inhabited (HAt A C B p) := ⟨fun _ _ _ _ => 0⟩

def homotopy (L : ∀ p, Contract A p) (R : ∀ p, Contract C p) (h : Extend B) :
    Homotopy F G where
  app := stage (Valid F G) Compatible (step_homotopy F G L R h)
  valid p := (stage_ok (Valid F G) Compatible (step_homotopy F G L R h) p).1
  natural {p q} f i j n e x y := by
    rcases (face_le f).eq_or_lt with he|hl
    · subst q
      rw [face_self f,A.res_id,B.res_id,C.res_id]
    · exact (stage_ok (Valid F G) Compatible (step_homotopy F G L R h) p).2 q hl f i j n e x y

end Tensor
end Diagram
end Monodromy.PL
