module

public import ArbitraryMonodromy.SingularDGABoundary

@[expose] public section

/-! Free extension of a differential graded algebra by a vector space of
generators of one degree. Homogeneous terms are identified when they
agree under all assignments respecting the prescribed differential.
This construction stays in the original universe of coefficient spaces. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l : ℕ}

structure Generators (A : DGA k) (n : ℕ) where
  V : ModuleCat.{0} k
  δ : V →ₗ[k] A.obj (n+1)
  closed (x : V) : A.d (n+1) (δ x) = 0

namespace Generators
variable (G : Generators A n)

structure Test where
  T : DGA k
  base : A.Hom T
  image : G.V →ₗ[k] T.obj n
  differential (x : G.V) : T.d n (image x) = base.map (n+1) (G.δ x)

inductive Term : ℕ → Type
  | coeff {i : ℕ} (a : A.obj i) : Term i
  | gen (v : G.V) : Term n
  | add {i : ℕ} (x y : Term i) : Term i
  | scale {i : ℕ} (c : k) (x : Term i) : Term i
  | prod {i j l : ℕ} (e : i+j=l) (x : Term i) (y : Term j) : Term l

variable {G}

def value (t : G.Test) : ∀ {i}, G.Term i → t.T.obj i
  | _, .coeff a => t.base.map _ a
  | _, .gen v => t.image v
  | _, .add x y => value t x + value t y
  | _, .scale c x => c • value t x
  | _, .prod e x y => t.T.mul _ _ _ e (value t x) (value t y)

def diff : ∀ {i}, G.Term i → G.Term (i+1)
  | _, .coeff a => .coeff (A.d _ a)
  | _, .gen v => .coeff (G.δ v)
  | _, .add x y => .add (diff x) (diff y)
  | _, .scale c x => .scale c (diff x)
  | _, .prod (i := i) e x y =>
    .add (.prod (by omega) (diff x) y) (.scale ((-1:k)^i) (.prod (by omega) x (diff y)))

lemma value_diff (t : G.Test) (x : G.Term i) :
    value t (diff x) = t.T.d i (value t x) := by
  induction x with
  | coeff a => exact t.base.map_d _ a
  | gen v => exact (t.differential v).symm
  | add x y hx hy => simp only [diff,value,hx,hy,map_add]
  | scale c x hx => simp only [diff,value,hx,map_smul]
  | prod e x y hx hy =>
    cases e
    simp only [diff,value,hx,hy,t.T.leibniz]

variable (G)

def relation (i : ℕ) : Setoid (G.Term i) where
  r x y := ∀ t : G.Test, value t x = value t y
  iseqv := ⟨fun _ _ => rfl,fun h t => (h t).symm,fun h f t => (h t).trans (f t)⟩

def Obj (i : ℕ) := Quotient (G.relation i)

variable {G}

def cls (x : G.Term i) : G.Obj i := Quotient.mk _ x

def ev (x : G.Obj i) (t : G.Test) : t.T.obj i :=
  Quotient.lift (s := G.relation i) (value t) (fun _ _ h => h t) x

lemma ev_mk (x : G.Term i) (t : G.Test) : ev (cls x) t = value t x := rfl

lemma ext {x y : G.Obj i} (h : ∀ t, ev x t = ev y t) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

lemma ev_inj : Function.Injective (ev (G := G) (i := i)) :=
  fun _ _ h => ext (congrFun h)

def raw (x : G.Obj i) : G.Term i := Quotient.out x

lemma value_raw (x : G.Obj i) (t : G.Test) : value t (raw x) = ev x t :=
  congrArg (fun z : G.Obj i => ev z t) (Quotient.out_eq x)

instance : Zero (G.Obj i) := ⟨cls (.coeff 0)⟩
instance : Add (G.Obj i) := ⟨fun x y => cls (.add (raw x) (raw y))⟩
def scalar (c : k) (x : G.Obj i) : G.Obj i := cls (.scale c (raw x))
instance : SMul k (G.Obj i) := ⟨scalar⟩
instance : SMul ℕ (G.Obj i) := ⟨fun n x => scalar (n:k) x⟩
instance : SMul ℤ (G.Obj i) := ⟨fun n x => scalar (n:k) x⟩
instance : Neg (G.Obj i) := ⟨scalar (-1:k)⟩
instance : Sub (G.Obj i) := ⟨fun x y => x + -y⟩

@[simp] lemma ev_zero (t : G.Test) : ev (0 : G.Obj i) t = 0 := map_zero (t.base.map i)

@[simp] lemma ev_add (x y : G.Obj i) (t : G.Test) : ev (x+y) t = ev x t + ev y t :=
  congrArg₂ (· + ·) (value_raw x t) (value_raw y t)

lemma ev_scalar (c : k) (x : G.Obj i) (t : G.Test) :
    ev (scalar c x) t = c • ev x t := congrArg (c • ·) (value_raw x t)

@[simp] lemma ev_smul (c : k) (x : G.Obj i) (t : G.Test) :
    ev (c • x) t = c • ev x t := ev_scalar c x t

@[simp] lemma ev_neg (x : G.Obj i) (t : G.Test) :
    ev (-x) t = -ev x t := (ev_scalar (-1:k) x t).trans (neg_one_smul k _)

instance : AddCommGroup (G.Obj i) :=
  ev_inj.addCommGroup ev (funext ev_zero) (fun x y => funext (ev_add x y))
    (fun x => funext (ev_neg x))
    (fun x y => funext fun t => by
      change ev (x + -y) t = ev x t - ev y t
      rw [ev_add,ev_neg,sub_eq_add_neg])
    (fun x n => funext fun t => (ev_scalar (n:k) x t).trans (Nat.cast_smul_eq_nsmul _ _ _))
    (fun x n => funext fun t => (ev_scalar (n:k) x t).trans (Int.cast_smul_eq_zsmul _ _ _))

instance : Module k (G.Obj i) :=
  Function.Injective.module k (⟨⟨ev,funext ev_zero⟩,fun x y => funext (ev_add x y)⟩ :
    G.Obj i →+ ((t : G.Test) → t.T.obj i)) ev_inj (fun c x => funext (ev_smul c x))

def D (i : ℕ) : G.Obj i →ₗ[k] G.Obj (i+1) where
  toFun x := cls (diff (raw x))
  map_add' x y := by
    apply ext
    intro t
    simp only [ev_add,ev_mk,value_diff,value_raw,map_add]
  map_smul' c x := by
    apply ext
    intro t
    simp only [RingHom.id_apply,ev_smul,ev_mk,value_diff,value_raw,map_smul]

@[simp] lemma ev_D (x : G.Obj i) (t : G.Test) :
    ev (D i x) t = t.T.d i (ev x t) := by
  change value t (diff (raw x)) = _
  rw [value_diff,value_raw]

def prod (i j l : ℕ) (e : i+j=l) : G.Obj i →ₗ[k] G.Obj j →ₗ[k] G.Obj l :=
  LinearMap.mk₂ k (fun x y => cls (.prod e (raw x) (raw y)))
    (fun x y z => ext fun t => by simp only [ev_mk,value,value_raw,ev_add,LinearMap.map_add₂])
    (fun c x y => ext fun t => by simp only [ev_mk,value,value_raw,ev_smul,LinearMap.map_smul₂])
    (fun x y z => ext fun t => by simp only [ev_mk,value,value_raw,ev_add,map_add])
    (fun c x y => ext fun t => by simp only [ev_mk,value,value_raw,ev_smul,map_smul])

@[simp] lemma ev_prod (e : i+j=l) (x : G.Obj i) (y : G.Obj j) (t : G.Test) :
    ev (prod i j l e x y) t = t.T.mul i j l e (ev x t) (ev y t) := by
  change value t (.prod e (raw x) (raw y)) = _
  rw [value,value_raw,value_raw]

def unit : G.Obj 0 := cls (.coeff A.unit)

@[simp] lemma ev_unit (t : G.Test) : ev unit t = t.T.unit := t.base.map_unit

variable (G)

def adjoin : DGA k where
  obj i := ModuleCat.of k (G.Obj i)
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

def incl : A.Hom G.adjoin where
  map _ := {
    toFun x := cls (.coeff x)
    map_add' x y := ext (G := G) fun t => by erw [ev_add]; exact map_add (t.base.map _) _ _
    map_smul' c x := ext (G := G) fun t => by
      erw [RingHom.id_apply,ev_smul]
      exact map_smul (t.base.map _) _ _
  }
  map_d i x := ext (G := G) fun t => by erw [ev_D]; exact t.base.map_d i x
  map_unit := rfl
  map_mul i j l e x y := ext (G := G) fun t => by erw [ev_prod]; exact t.base.map_mul i j l e x y

def generator : G.V →ₗ[k] G.adjoin.obj n where
  toFun x := cls (.gen x)
  map_add' x y := ext (G := G) fun t => by erw [ev_add]; exact map_add t.image _ _
  map_smul' c x := ext (G := G) fun t => by erw [RingHom.id_apply,ev_smul]; exact map_smul t.image _ _

lemma generator_d (x : G.V) :
    G.adjoin.d n (G.generator x) = G.incl.map (n+1) (G.δ x) :=
  ext (G := G) fun t => by erw [ev_D]; exact t.differential x

variable {G}

def Test.lift (t : G.Test) : G.adjoin.Hom t.T where
  map _ := {
    toFun x := ev x t
    map_add' x y := ev_add x y t
    map_smul' c x := ev_smul c x t
  }
  map_d _ x := ev_D x t
  map_unit := ev_unit t
  map_mul _ _ _ e x y := ev_prod e x y t

@[simp] lemma Test.lift_incl (t : G.Test) (x : A.obj i) :
    t.lift.map i (G.incl.map i x) = t.base.map i x := rfl

@[simp] lemma Test.lift_generator (t : G.Test) (x : G.V) :
    t.lift.map n (G.generator x) = t.image x := rfl

end Generators
end Monodromy.PL.DGA
