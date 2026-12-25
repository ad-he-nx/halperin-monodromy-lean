module

public import ArbitraryMonodromy.BarBaseChange

/-! Evaluation of a free extension in any commutative square, and
the comparison over its original base. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {M A B C : DGA ℚ} {n i j l r s : ℕ}

namespace Extension
variable (E : Extension M) (I : Frame E.F) (f : M.Hom A)

variable (u : A.Hom B) (v : E.P.Hom B)
  (c : ∀ i x, v.map i (E.ι.map i x) = u.map i (f.map i x))

def ev (n : ℕ) : I.Pack A n →ₗ[ℚ] B.obj n :=
  I.fold fun i j e =>
    ((B.mul i j n e).comp (u.map i)).compl₂ ((v.map j).comp (E.lift.map j))

lemma ev_put (e : i+j=n) (x : A.obj i) (y : E.F.obj j) :
    E.ev I u v n (I.put A e x y) =
      B.mul i j n e (u.map i x) (v.map j (E.lift.map j y)) := by
  rw [ev,Frame.fold_put]
  rfl

include c in
lemma ev_push (e : i+j=n) (x : A.obj i) (y : E.P.obj j) :
    E.ev I u v n (E.push I f e x y) = B.mul i j n e (u.map i x) (v.map j y) := by
  apply DFunLike.congr_fun (E.ext (T := (E.ev I u v n).comp (E.push I f e x))
    (U := (B.mul i j n e (u.map i x)).comp (v.map j)) ?_) y
  intro l r h z w
  subst j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_μ,ev_put,u.map_mul,
    μ_apply,v.map_mul,c]
  have en : i+l+r=n := by omega
  cases en
  exact B.assoc _ _ _ _ _ _

def evaluate (c : ∀ i x, v.map i (E.ι.map i x) = u.map i (f.map i x)) :
    (E.space I f).Map (co B) where
  app := E.ev I u v
  comm n x := by
    apply DFunLike.congr_fun (I.ext
      (g := (E.ev I u v (n+1)).comp (E.diff I f n))
      (h := (B.d n).comp (E.ev I u v n)) ?_) x
    intro i j e a y
    subst n
    rw [LinearMap.comp_apply,LinearMap.comp_apply,diff_put,map_add,map_smul,
      E.ev_push I f u v c,ev_put,ev_put,v.map_d,u.map_d,B.leibniz]

lemma ev_natural {A' B' : DGA ℚ} (u' : A'.Hom B') (v' : E.P.Hom B')
    (a : A.Hom A') (b : B.Hom B')
    (ha : ∀ i x, b.map i (u.map i x) = u'.map i (a.map i x))
    (hb : ∀ i x, b.map i (v.map i x) = v'.map i x)
    (n : ℕ) (x : I.Pack A n) :
    b.map n (E.ev I u v n x) = E.ev I u' v' n (I.map a n x) := by
  apply DFunLike.congr_fun (I.ext (g := (b.map n).comp (E.ev I u v n))
    (h := (E.ev I u' v' n).comp (I.map a _)) ?_) x
  intro i j e z w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Frame.map_put,ev_put,ev_put,b.map_mul,ha,hb]

def original : (E.space I (.id M)).Map (co E.P) :=
  E.evaluate I (.id M) E.ι (.id E.P) (fun _ _ => rfl)

theorem original_quasi : (E.original I).Quasi := by
  apply Cx.Map.quasi_bij
  intro n
  let g := E.ev I E.ι (.id E.P) n
  obtain ⟨t,ht⟩ := E.linear n (V := I.Pack M n) (fun i j e => I.put M e)
  have he (i j : ℕ) (e : i+j=n) x y :
      g (I.put M e x y) = E.μ i j n e x y := E.ev_put I E.ι (.id E.P) e x y
  have e₁ : t.comp g = LinearMap.id := by
    apply I.ext
    intro i j e x y
    rw [LinearMap.comp_apply,he,μ_apply,ht]
    rfl
  have e₂ : g.comp t = LinearMap.id := by
    apply E.ext
    intro i j e x y
    rw [LinearMap.comp_apply,μ_apply,ht,he]
    rfl
  exact ⟨Function.LeftInverse.injective (f:=g) (g:=t) (fun x => DFunLike.congr_fun e₁ x),
    Function.RightInverse.surjective (f:=g) (g:=t) (fun x => DFunLike.congr_fun e₂ x)⟩

theorem acyclic_quasi (B : DGA ℚ) (w : E.P.Hom B) (hb : B.SimplyConnected)
    (acy : ∀ i, Subsingleton (B.H (i+1))) : (chain w).Quasi where
  inj n x dx b := by
    cases n with
    | zero =>
      obtain ⟨c,rfl⟩ := E.degreeZero x
      change w.map 0 (c • E.P.unit) = 0 at b
      rw [map_smul,w.map_unit] at b
      exact show c • E.P.unit = 0 by rw [(smul_eq_zero.mp b).resolve_right hb.unit_ne,zero_smul]
    | succ n => exact E.exact _ _ dx
  sur n y dy := by
    change B.obj n at y
    change B.d n y = 0 at dy
    cases n with
    | zero =>
      obtain ⟨c,hc⟩ := hb.constants ⟨y,dy⟩
      change y = c • B.unit at hc
      refine ⟨c • E.P.unit,?_,?_⟩
      · change E.P.d 0 _ = 0
        rw [map_smul,E.P.closed,smul_zero]
      · change w.map 0 (c • E.P.unit) - y = 0
        rw [map_smul,w.map_unit,hc,sub_self]
    | succ n =>
      refine ⟨0,map_zero _,?_⟩
      rw [map_zero]
      change ∃ a : B.obj n, B.d n a = 0 - y
      rw [zero_sub]
      exact (bd_iff (A:=B) (n:=n+1) ⟨-y,by change B.d _ (-y) = 0; rw [map_neg,dy,neg_zero]⟩).mpr
        ((acy n).elim _ _)

include c in
theorem evaluate_quasi (hr : M.Reduced) (hf : f.QuasiIso) (hb : B.SimplyConnected)
    (acy : ∀ i, Subsingleton (B.H (i+1))) : (E.evaluate I f u v c).Quasi := by
  have extm {X Y : Cx} {a b : X.Map Y} (h : ∀ n, a.app n = b.app n) : a = b := by
    cases a; cases b; congr; exact funext h
  let R := E.res I (.id M) f (t:=f) (fun _ _ => rfl)
  have hR : R.Quasi := E.res_quasi I (.id M) hr f (t:=f) (fun _ _ => rfl) ((chain_iff f).mpr hf)
  apply hR.cancel
  have e : (E.evaluate I f u v c).comp R = (chain v).comp (E.original I) := by
    suffices he : ∀ (n : ℕ), (E.ev I u v n).comp (I.map f n) =
        (v.map n).comp (E.ev I E.ι (.id E.P) n) from extm he
    intro n
    exact LinearMap.ext fun x => (E.ev_natural I E.ι (.id E.P) u v f v c (fun _ _ => rfl) n x).symm
  rw [e]
  exact (E.acyclic_quasi B v hb acy).comp (E.original_quasi I)

end Extension
end Monodromy.PL.Bar
