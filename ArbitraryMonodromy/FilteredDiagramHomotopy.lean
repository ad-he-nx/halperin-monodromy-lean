module

public import ArbitraryMonodromy.FilteredDiagramMap

@[expose] public section

/-! Any two natural comparisons are naturally chain homotopic.
A partial homotopy on the faces is extended linearly, then corrected
by applying its residual to a contraction of the source. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
variable {A B : Diagram k} {p q r n i j : ℕ}

abbrev HAt (A B : Diagram k) (p : ℕ) :=
  ∀ n : ℕ, A.obj p (n+1) →ₗ[k] B.obj p n

def CompatibleH (p q : ℕ) (H : HAt A B p) (K : HAt A B q) : Prop :=
  ∀ (f : Face q p) n x, B.res f n (H n x) = K n (A.res f (n+1) x)

def boundary (H : HAt A B p) : At A B p
  | 0 => (H 0).comp (A.d p 0)
  | n+1 => (B.d p n).comp (H n) + (H (n+1)).comp (A.d p (n+1))

lemma boundary_zero (H : HAt A B p) (x : A.obj p 0) :
    boundary H 0 x = H 0 (A.d p 0 x) := rfl

lemma boundary_succ (H : HAt A B p) (n : ℕ) (x : A.obj p (n+1)) :
    boundary H (n+1) x = B.d p n (H n x) + H (n+1) (A.d p (n+1) x) := rfl

variable (F G : Map A B)

def ValidH (p : ℕ) (H : HAt A B p) : Prop :=
  ∀ n x, F.app p n x - G.app p n x = boundary H n x

def residual (H : HAt A B p) : At A B p :=
  fun n => F.app p n - G.app p n - boundary H n

lemma residual_apply (H : HAt A B p) (n : ℕ) (x : A.obj p n) :
    residual F G H n x = F.app p n x - G.app p n x - boundary H n x := rfl

lemma residual_unit (H : HAt A B p) :
    residual F G H 0 (A.unit p) = 0 := by
  rw [residual_apply,(F.valid p).unit,(G.valid p).unit,boundary_zero,A.closed,map_zero,
    sub_self,sub_zero]

lemma residual_chain (H : HAt A B p) (n : ℕ) (x : A.obj p n) :
    residual F G H (n+1) (A.d p n x) = B.d p n (residual F G H n x) := by
  rw [residual_apply,residual_apply,(F.valid p).chain,(G.valid p).chain,
    boundary_succ,A.dd,map_zero,add_zero,map_sub,map_sub]
  cases n with
  | zero => rfl
  | succ n => rw [boundary_succ,map_add,B.dd,zero_add]

lemma residual_face {H : HAt A B p} {K : HAt A B q} (hv : ValidH F G q K)
    (hc : CompatibleH p q H K) (f : Face q p) (n : ℕ) (x : A.obj p n) :
    B.res f n (residual F G H n x) = 0 := by
  rw [residual_apply,map_sub,map_sub,F.natural,G.natural,hv,sub_eq_zero]
  cases n with
  | zero => rw [boundary_zero,boundary_zero,hc f,A.res_d]
  | succ n => rw [boundary_succ,boundary_succ,map_add,B.res_d,hc f,hc f,A.res_d]

def adjust (C : Contract A p) (H : HAt A B p) : HAt A B p :=
  fun n => H n + (residual F G H n).comp (C.h n)

lemma adjust_valid (C : Contract A p) (H : HAt A B p) :
    ValidH F G p (adjust F G C H) := by
  intro n x
  have he : F.app p n x - G.app p n x = boundary H n x + residual F G H n x := by
    rw [residual_apply,add_sub_cancel]
  rw [he]
  cases n with
  | zero =>
    rw [boundary_zero,boundary_zero]
    have hr := congrArg (residual F G H 0) (C.zero x)
    rw [map_add,map_smul,residual_unit,smul_zero,add_zero] at hr
    rw [← hr]
    rfl
  | succ n =>
    rw [boundary_succ,boundary_succ]
    have hr := congrArg (residual F G H (n+1)) (C.succ n x)
    rw [map_add,residual_chain] at hr
    rw [← hr]
    unfold adjust
    rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      map_add,add_add_add_comm]

lemma adjust_compatible (C : Contract A p) {H : HAt A B p} {K : HAt A B q}
    (hv : ValidH F G q K) (hc : CompatibleH p q H K) :
    CompatibleH p q (adjust F G C H) K := by
  intro f n x
  unfold adjust
  rw [LinearMap.add_apply,LinearMap.comp_apply,map_add,hc f,residual_face F G hv hc,add_zero]

lemma step_homotopy (C : ∀ p, Contract A p) (h : Extend B) :
    Step (T:=HAt A B) (ValidH F G) CompatibleH := by
  intro p K v c
  have he (n : ℕ) := linear_extension h p n
    (fun q hq f => (K q hq n).comp (A.res f (n+1)))
    (by
      intro q hq f r hr g x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,c q hq r hr g,A.res_comp])
  choose H hh using he
  exact ⟨adjust F G (C p) H,adjust_valid _ _ _ _,fun q hq =>
    adjust_compatible _ _ _ (v _ hq) (fun f n x => hh n q hq f x)⟩

structure Homotopy where
  app (p : ℕ) : HAt A B p
  valid (p : ℕ) : ValidH F G p (app p)
  natural {p q : ℕ} (f : Face q p) n (x : A.obj p (n+1)) :
    B.res f n (app p n x) = app q n (A.res f (n+1) x)

def homotopy (C : ∀ p, Contract A p) (h : Extend B) : Homotopy F G where
  app := stage (ValidH F G) CompatibleH (step_homotopy F G C h)
  valid p := (stage_ok (ValidH F G) CompatibleH (step_homotopy F G C h) p).1
  natural {p q} f n x := by
    rcases (face_le f).eq_or_lt with he|hl
    · subst q
      rw [face_self f,A.res_id,B.res_id]
    · exact (stage_ok (ValidH F G) CompatibleH (step_homotopy F G C h) p).2 q hl f n x

end Diagram
end Monodromy.PL
