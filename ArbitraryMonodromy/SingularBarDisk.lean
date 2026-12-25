module

public import ArbitraryMonodromy.SingularBarExtension

@[expose] public section

/-! Free rational commutative DGA on pairs y, x with d y = x.
The generators y in degree i+1 are parametrized by V i. Agreement
in all test algebras gives the defining congruence. -/

noncomputable section
namespace Monodromy.PL.Bar.Disk

variable (V : ℕ → ModuleCat.{0} ℚ) {n i j l : ℕ}

structure Test where
  T : DGA ℚ
  image (i : ℕ) : V i →ₗ[ℚ] T.obj (i+1)

inductive Term : ℕ → Type
  | zero {i : ℕ} : Term i
  | one : Term 0
  | first {i : ℕ} (v : V i) : Term (i+1)
  | second {i : ℕ} (v : V i) : Term (i+2)
  | add {i : ℕ} (x y : Term i) : Term i
  | scale {i : ℕ} (c : ℚ) (x : Term i) : Term i
  | prod {i j l : ℕ} (e : i+j=l) (x : Term i) (y : Term j) : Term l

variable {V}

def value (t : Test V) : ∀ {i}, Term V i → t.T.obj i
  | _, .zero => 0
  | _, .one => t.T.unit
  | _, .first v => t.image _ v
  | _, .second v => t.T.d _ (t.image _ v)
  | _, .add x y => value t x + value t y
  | _, .scale c x => c • value t x
  | _, .prod e x y => t.T.mul _ _ _ e (value t x) (value t y)

def diff : ∀ {i}, Term V i → Term V (i+1)
  | _, .zero => .zero
  | _, .one => .zero
  | _, .first v => .second v
  | _, .second _ => .zero
  | _, .add x y => .add (diff x) (diff y)
  | _, .scale c x => .scale c (diff x)
  | _, .prod (i := i) e x y =>
    .add (.prod (by omega) (diff x) y) (.scale ((-1:ℚ)^i) (.prod (by omega) x (diff y)))

lemma value_diff (t : Test V) (x : Term V i) :
    value t (diff x) = t.T.d i (value t x) := by
  induction x with
  | zero => exact (map_zero _).symm
  | one => exact t.T.closed.symm
  | first v => rfl
  | second v => exact (t.T.dd _ _).symm
  | add x y hx hy => simp only [diff,value,hx,hy,map_add]
  | scale c x hx => simp only [diff,value,hx,map_smul]
  | prod e x y hx hy =>
    cases e
    simp only [diff,value,hx,hy,t.T.leibniz]

variable (V)

def relation (i : ℕ) : Setoid (Term V i) where
  r x y := ∀ t : Test V, value t x = value t y
  iseqv := ⟨fun _ _ => rfl,fun h t => (h t).symm,fun h f t => (h t).trans (f t)⟩

def Obj (i : ℕ) := Quotient (relation V i)

variable {V}

def cls (x : Term V i) : Obj V i := Quotient.mk _ x

def ev (x : Obj V i) (t : Test V) : t.T.obj i :=
  Quotient.lift (s := relation V i) (value t) (fun _ _ h => h t) x

lemma ev_mk (x : Term V i) (t : Test V) : ev (cls x) t = value t x := rfl

lemma ext {x y : Obj V i} (h : ∀ t, ev x t = ev y t) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

lemma ev_inj : Function.Injective (ev (V := V) (i := i)) :=
  fun _ _ h => ext (congrFun h)

def raw (x : Obj V i) : Term V i := Quotient.out x

lemma value_raw (x : Obj V i) (t : Test V) : value t (raw x) = ev x t :=
  congrArg (fun z : Obj V i => ev z t) (Quotient.out_eq x)

instance : Zero (Obj V i) := ⟨cls (.zero)⟩
instance : Add (Obj V i) := ⟨fun x y => cls (.add (raw x) (raw y))⟩
def scalar (c : ℚ) (x : Obj V i) : Obj V i := cls (.scale c (raw x))
instance : SMul ℚ (Obj V i) := ⟨scalar⟩
instance : SMul ℕ (Obj V i) := ⟨fun n x => scalar (n:ℚ) x⟩
instance : SMul ℤ (Obj V i) := ⟨fun n x => scalar (n:ℚ) x⟩
instance : Neg (Obj V i) := ⟨scalar (-1:ℚ)⟩
instance : Sub (Obj V i) := ⟨fun x y => x + -y⟩

@[simp] lemma ev_zero (t : Test V) : ev (0 : Obj V i) t = 0 := rfl

@[simp] lemma ev_add (x y : Obj V i) (t : Test V) : ev (x+y) t = ev x t + ev y t :=
  congrArg₂ (· + ·) (value_raw x t) (value_raw y t)

lemma ev_scalar (c : ℚ) (x : Obj V i) (t : Test V) :
    ev (scalar c x) t = c • ev x t := congrArg (c • ·) (value_raw x t)

@[simp] lemma ev_smul (c : ℚ) (x : Obj V i) (t : Test V) :
    ev (c • x) t = c • ev x t := ev_scalar c x t

@[simp] lemma ev_neg (x : Obj V i) (t : Test V) :
    ev (-x) t = -ev x t := (ev_scalar (-1:ℚ) x t).trans (neg_one_smul ℚ _)

instance : AddCommGroup (Obj V i) :=
  ev_inj.addCommGroup ev (funext ev_zero) (fun x y => funext (ev_add x y))
    (fun x => funext (ev_neg x))
    (fun x y => funext fun t => by
      change ev (x + -y) t = ev x t - ev y t
      rw [ev_add,ev_neg,sub_eq_add_neg])
    (fun x n => funext fun t => (ev_scalar (n:ℚ) x t).trans (Nat.cast_smul_eq_nsmul _ _ _))
    (fun x n => funext fun t => (ev_scalar (n:ℚ) x t).trans (Int.cast_smul_eq_zsmul _ _ _))

instance : Module ℚ (Obj V i) :=
  Function.Injective.module ℚ (⟨⟨ev,funext ev_zero⟩,fun x y => funext (ev_add x y)⟩ :
    Obj V i →+ ((t : Test V) → t.T.obj i)) ev_inj (fun c x => funext (ev_smul c x))

def D (i : ℕ) : Obj V i →ₗ[ℚ] Obj V (i+1) where
  toFun x := cls (diff (raw x))
  map_add' x y := by
    apply ext
    intro t
    simp only [ev_add,ev_mk,value_diff,value_raw,map_add]
  map_smul' c x := by
    apply ext
    intro t
    simp only [RingHom.id_apply,ev_smul,ev_mk,value_diff,value_raw,map_smul]

@[simp] lemma ev_D (x : Obj V i) (t : Test V) :
    ev (D i x) t = t.T.d i (ev x t) := by
  change value t (diff (raw x)) = _
  rw [value_diff,value_raw]

def prod (i j l : ℕ) (e : i+j=l) : Obj V i →ₗ[ℚ] Obj V j →ₗ[ℚ] Obj V l :=
  LinearMap.mk₂ ℚ (fun x y => cls (.prod e (raw x) (raw y)))
    (fun x y z => ext fun t => by simp only [ev_mk,value,value_raw,ev_add,LinearMap.map_add₂])
    (fun c x y => ext fun t => by simp only [ev_mk,value,value_raw,ev_smul,LinearMap.map_smul₂])
    (fun x y z => ext fun t => by simp only [ev_mk,value,value_raw,ev_add,map_add])
    (fun c x y => ext fun t => by simp only [ev_mk,value,value_raw,ev_smul,map_smul])

@[simp] lemma ev_prod (e : i+j=l) (x : Obj V i) (y : Obj V j) (t : Test V) :
    ev (prod i j l e x y) t = t.T.mul i j l e (ev x t) (ev y t) := by
  change value t (.prod e (raw x) (raw y)) = _
  rw [value,value_raw,value_raw]

def unit : Obj V 0 := cls (.one)

@[simp] lemma ev_unit (t : Test V) : ev unit t = t.T.unit := rfl

variable (V)

def algebra : DGA ℚ where
  obj i := ModuleCat.of ℚ (Obj V i)
  d := D
  dd i x := ext fun t => by rw [ev_D,ev_D,t.T.dd,ev_zero]
  unit := unit
  closed := ext fun t => by rw [ev_D,ev_unit,t.T.closed,ev_zero]
  mul := prod
  one_mul i x := ext fun t => by rw [ev_prod,ev_unit,t.T.one_mul]
  mul_one i x := ext fun t => by rw [ev_prod,ev_unit,t.T.mul_one]
  comm i j x y := ext fun t => by rw [ev_prod,ev_smul,ev_prod,t.T.comm]
  assoc i j l x y z := ext fun t => by rw [ev_prod,ev_prod,ev_prod,ev_prod,t.T.assoc]
  leibniz i j x y := ext fun t => by
    rw [ev_D,ev_prod,t.T.leibniz,ev_add,ev_smul,ev_prod,ev_prod,ev_D,ev_D]


def y (n : ℕ) : V n →ₗ[ℚ] (algebra V).obj (n+1) where
  toFun x := cls (.first x)
  map_add' x y := ext (V := V) fun t => by erw [ev_add]; exact map_add (t.image n) _ _
  map_smul' c x := ext (V := V) fun t => by
    erw [RingHom.id_apply,ev_smul]; exact map_smul (t.image n) _ _

def x (n : ℕ) : V n →ₗ[ℚ] (algebra V).obj (n+2) :=
  ((algebra V).d (n+1)).comp (y V n)

lemma dy (v : V n) : (algebra V).d (n+1) (y V n v) = x V n v := rfl
lemma dx (v : V n) : (algebra V).d (n+2) (x V n v) = 0 := (algebra V).dd _ _

def lift (T : DGA ℚ) (f : ∀ i, V i →ₗ[ℚ] T.obj (i+1)) : (algebra V).Hom T where
  map _ := {
    toFun z := ev z ⟨T,f⟩
    map_add' z w := ev_add z w ⟨T,f⟩
    map_smul' c z := ev_smul c z ⟨T,f⟩
  }
  map_d _ z := ev_D z ⟨T,f⟩
  map_unit := rfl
  map_mul _ _ _ e z w := ev_prod e z w ⟨T,f⟩

lemma lift_y (T : DGA ℚ) (f : ∀ i, V i →ₗ[ℚ] T.obj (i+1)) (v : V n) :
    (lift V T f).map _ (y V n v) = f n v := rfl

lemma lift_x (T : DGA ℚ) (f : ∀ i, V i →ₗ[ℚ] T.obj (i+1)) (v : V n) :
    (lift V T f).map _ (x V n v) = T.d (n+1) (f n v) := (lift V T f).map_d _ _

end Monodromy.PL.Bar.Disk
