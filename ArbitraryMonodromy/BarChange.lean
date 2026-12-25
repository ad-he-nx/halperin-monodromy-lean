module

public import ArbitraryMonodromy.BarPack

/-! Scalar extension of the acyclic free path module. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {M A B C : DGA ℚ} {n i j l r s : ℕ}

namespace Extension
variable (E : Extension M) (I : Frame E.F) (f : M.Hom A)


def kernelMap (e : i+j=n) (p q : ℕ) (h : p+q=j) :
    M.obj p →ₗ[ℚ] E.F.obj q →ₗ[ℚ] A.obj i →ₗ[ℚ] I.Pack A n :=
  LinearMap.mk₂ ℚ (fun x y =>
    ((I.put A (by omega : i+p+q=n)).flip y).comp
      ((A.mul i p (i+p) rfl).flip (f.map p x)))
    (by intro x z y; rw [map_add,map_add,LinearMap.comp_add])
    (by intro c x y; rw [map_smul,map_smul,LinearMap.comp_smul])
    (by intro x y z; rw [map_add,LinearMap.add_comp])
    (by intro c x y; rw [map_smul,LinearMap.smul_comp])

def push (e : i+j=n) : A.obj i →ₗ[ℚ] E.P.obj j →ₗ[ℚ] I.Pack A n :=
  (E.linear j (E.kernelMap I f e)).choose.flip

lemma push_μ (e : i+j=n) (h : l+r=j) (x : A.obj i) (z : M.obj l) (y : E.F.obj r) :
    E.push I f e x (E.μ l r j h z y) =
      I.put A (by omega : i+l+r=n) (A.mul i l (i+l) rfl x (f.map l z)) y :=
  DFunLike.congr_fun ( (E.linear j (E.kernelMap I f e)).choose_spec l r h z y) x

lemma push_lift (e : i+j=n) (x : A.obj i) (y : E.F.obj j) :
    E.push I f e x (E.lift.map j y) = I.put A e x y := by
  rw [← E.μ_unit y,push_μ,f.map_unit]
  exact congrArg (fun z => I.put A e z y) (A.mul_one i x)

lemma push_balance (e : i+j=n) (h : l+r=j) (x : A.obj i) (z : M.obj l) (y : E.P.obj r) :
    E.push I f e x (E.P.mul l r j h (E.ι.map l z) y) =
      E.push I f (by omega : i+l+r=n) (A.mul i l (i+l) rfl x (f.map l z)) y := by
  subst j n
  apply DFunLike.congr_fun (E.ext (T := (E.push I f rfl x).comp
    (E.P.mul l r _ rfl (E.ι.map l z))) (U := E.push I f (by omega : i+l+r=i+(l+r))
      (A.mul i l _ rfl x (f.map l z))) ?_) y
  intro p q eq u v
  subst r
  rw [LinearMap.comp_apply,push_μ,μ_apply]
  have ha := E.P.assoc l p q (E.ι.map l z) (E.ι.map p u) (E.lift.map q v)
  have assoc (w : ℕ) (hw : l+p+q=w) :
      E.P.mul l (p+q) w (by omega) (E.ι.map l z)
        (E.P.mul p q _ rfl (E.ι.map p u) (E.lift.map q v)) =
      E.μ (l+p) q w hw (M.mul l p _ rfl z u) v := by
    subst w
    rw [μ_apply,E.ι.map_mul,ha]
  rw [assoc _ (by omega),push_μ,f.map_mul]
  have hu (w : ℕ) (hw : i+l+p=w) :
      I.put A (by omega : w+q=i+(l+(p+q))) (A.mul i (l+p) w (by omega) x
        (A.mul l p _ rfl (f.map l z) (f.map p u))) v =
      I.put A (by omega : i+l+p+q=i+(l+(p+q))) (A.mul (i+l) p _ rfl
        (A.mul i l _ rfl x (f.map l z)) (f.map p u)) v := by
    subst w
    rw [A.assoc]
  exact hu _ (by omega)

def diff (n : ℕ) : I.Pack A n →ₗ[ℚ] I.Pack A (n+1) :=
  I.fold fun i j e =>
    (I.put A (by omega : i+1+j=n+1)).comp (A.d i) +
    (-1:ℚ)^i • (E.push I f (by omega : i+(j+1)=n+1)).compl₂
      ((E.P.d j).comp (E.lift.map j))

lemma diff_put (e : i+j=n) (x : A.obj i) (y : E.F.obj j) :
    E.diff I f n (I.put A e x y) = I.put A (by omega : i+1+j=n+1) (A.d i x) y +
      (-1:ℚ)^i • E.push I f (by omega : i+(j+1)=n+1) x (E.P.d j (E.lift.map j y)) := by
  rw [diff,Frame.fold_put]
  rfl

lemma push_balance' (e : i+j=n) (h : l+r=j) (w : i+l=s) (x : A.obj i)
    (z : M.obj l) (y : E.P.obj r) :
    E.push I f e x (E.P.mul l r j h (E.ι.map l z) y) =
      E.push I f (by omega : s+r=n) (A.mul i l s w x (f.map l z)) y := by
  subst s
  exact E.push_balance I f e h x z y

theorem diff_push (e : i+j=n) (x : A.obj i) (y : E.P.obj j) :
    E.diff I f n (E.push I f e x y) = E.push I f (by omega : i+1+j=n+1) (A.d i x) y +
      (-1:ℚ)^i • E.push I f (by omega : i+(j+1)=n+1) x (E.P.d j y) := by
  apply DFunLike.congr_fun (E.ext (T := (E.diff I f n).comp (E.push I f e x))
    (U := E.push I f (by omega : i+1+j=n+1) (A.d i x) +
      (-1:ℚ)^i • (E.push I f (by omega : i+(j+1)=n+1) x).comp (E.P.d j)) ?_) y
  intro l r h z u
  subst j
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply]
  rw [push_μ,diff_put,push_μ,μ_apply,E.P.leibniz,← E.ι.map_d,map_add,map_smul,
    E.push_balance' _ _ _ _ (by omega : i+(l+1)=i+l+1),E.push_balance,
    f.map_d,E.push_lift,A.leibniz,LinearMap.map_add₂,LinearMap.map_smul₂,
    smul_add,smul_smul,pow_add,add_assoc]
  congr 1
  have aux (s : ℕ) (h : i+1+l=s) :
      I.put A (by omega : s+r=n+1) (A.mul (i+1) l s h (A.d i x) (f.map l z)) u =
        I.put A (by omega : i+1+l+r=n+1) (A.mul (i+1) l _ rfl (A.d i x) (f.map l z)) u := by
    subst s
    rfl
  exact aux _ (by omega)

theorem square (n : ℕ) (z : I.Pack A n) :
    E.diff I f (n+1) (E.diff I f n z) = 0 := by
  apply DFunLike.congr_fun (I.ext (g := (E.diff I f (n+1)).comp (E.diff I f n)) (h := 0) ?_) z
  intro i j e x y
  rw [LinearMap.comp_apply,← E.push_lift I f,diff_push,map_add,map_smul,
    diff_push,diff_push,A.dd,E.P.dd,LinearMap.map_zero₂,map_zero,smul_zero,
    zero_add,add_zero,pow_succ, mul_neg_one,neg_smul,neg_add_cancel]
  rfl

theorem natural (g : A.Hom B) {t : M.Hom B}
    (h : ∀ i x, g.map i (f.map i x) = t.map i x)
    (n : ℕ) (x : I.Pack A n) :
    I.map g _ (E.diff I f n x) = E.diff I t n (I.map g n x) := by
  apply DFunLike.congr_fun (I.ext (g := (I.map g _).comp (E.diff I f n))
    (h := (E.diff I t n).comp (I.map g _)) ?_) x
  intro i j e a y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,diff_put,map_add,map_smul,
    Frame.map_put,Frame.map_put,diff_put,g.map_d]
  congr 2
  apply DFunLike.congr_fun (E.ext (T := (I.map g _).comp
    (E.push I f (by omega : i+(j+1)=n+1) a))
    (U := E.push I t (by omega : i+(j+1)=n+1) (g.map i a)) ?_)
  intro p q eq u v
  rw [LinearMap.comp_apply,push_μ,push_μ,Frame.map_put,g.map_mul,h]

end Extension
end Monodromy.PL.Bar
