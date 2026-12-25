module

public import ArbitraryMonodromy.SingularDGA

@[expose] public section

/-! Boundary algebras for the recursive simplex construction.
A layer records its proper face targets. Compatibility is stated
for every identification of an inner target with the algebra already
chosen for that face. This permits ordinary strong recursion without
a universe of truncated diagrams or any choices of extension maps. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {p q r n i j : ℕ}

namespace Hom
variable {A B C : DGA k}

def id (A : DGA k) : A.Hom A where
  map _ := LinearMap.id
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  map n := (g.map n).comp (f.map n)
  map_d n x := (congrArg (g.map _) (f.map_d n x)).trans (g.map_d _ _)
  map_unit := (congrArg (g.map _) f.map_unit).trans g.map_unit
  map_mul i j n e x y :=
    (congrArg (g.map _) (f.map_mul i j n e x y)).trans (g.map_mul _ _ _ e _ _)

def cast (f : A.Hom B) (h : B = C) : A.Hom C := h ▸ f

end Hom

structure Layer (k : Type) [Field k] (p : ℕ) where
  A : DGA k
  contract : A.Contract
  target : ∀ q, q < p → DGA k
  res : ∀ q (hq : q < p), Face q p → A.Hom (target q hq)

abbrev Lower (k : Type) [Field k] (p : ℕ) := ∀ q, q < p → Layer k q

namespace Lower
variable (L : Lower k p)

structure Slot (p : ℕ) where
  q : ℕ
  h : q < p
  f : Face q p

abbrev Assignment (n : ℕ) := (s : Slot p) → (L s.q s.h).A.obj n

def Compatible (b : Assignment L n) : Prop :=
  ∀ q (hq : q < p) (f : Face q p) r (hr : r < q) (g : Face r q)
    (e : (L q hq).target r hr = (L r (lt_trans hr hq)).A),
    (((L q hq).res r hr g).cast e).map n (b ⟨q,hq,f⟩) =
      b ⟨r,lt_trans hr hq,g.trans f⟩

def boundary (n : ℕ) : Submodule k (Assignment L n) where
  carrier := {b | Compatible L b}
  zero_mem' := fun _ _ _ _ _ _ _ => map_zero _
  add_mem' {x y} hx hy q hq f r hr g e :=
    (map_add _ (x ⟨q,hq,f⟩) (y ⟨q,hq,f⟩)).trans (congrArg₂ (·+·)
      (hx q hq f r hr g e) (hy q hq f r hr g e))
  smul_mem' a x hx q hq f r hr g e :=
    (map_smul _ a (x ⟨q,hq,f⟩)).trans (congrArg (a • ·) (hx q hq f r hr g e))

lemma ext {x y : boundary L n} (e : ∀ q h f, x.val ⟨q,h,f⟩ = y.val ⟨q,h,f⟩) : x = y :=
  Subtype.ext (funext fun s => e s.q s.h s.f)

def d (n : ℕ) : boundary L n →ₗ[k] boundary L (n+1) where
  toFun x := ⟨fun s => (L s.q s.h).A.d n (x.val s),by
    intro q hq f r hr g e
    exact ((((L q hq).res r hr g).cast e).map_d n _).trans
      (congrArg ((L r _).A.d n) (x.property q hq f r hr g e))⟩
  map_add' x y := ext L fun q h f => map_add ((L q h).A.d n) (x.val ⟨q,h,f⟩) (y.val ⟨q,h,f⟩)
  map_smul' a x := ext L fun q h f => map_smul ((L q h).A.d n) a (x.val ⟨q,h,f⟩)

def unit : boundary L 0 :=
  ⟨fun s => (L s.q s.h).A.unit,fun q hq _ r hr g e =>
    (((L q hq).res r hr g).cast e).map_unit⟩

def times (e : i+j=n) (x : boundary L i) (y : boundary L j) : boundary L n :=
  ⟨fun s => (L s.q s.h).A.mul i j n e (x.val s) (y.val s),by
    intro q hq f r hr g h
    exact ((((L q hq).res r hr g).cast h).map_mul i j n e _ _).trans
      (congrArg₂ (fun a b => (L r (lt_trans hr hq)).A.mul i j n e a b)
        (x.property q hq f r hr g h) (y.property q hq f r hr g h))⟩

def mul (i j n : ℕ) (e : i+j=n) : boundary L i →ₗ[k] boundary L j →ₗ[k] boundary L n :=
  LinearMap.mk₂ k (times L e)
    (fun x x' y => ext L fun q h f => by
      change ((L q h).A.mul i j n e (x.val ⟨q,h,f⟩ + x'.val ⟨q,h,f⟩)) (y.val ⟨q,h,f⟩) = _
      rw [map_add,LinearMap.add_apply]
      rfl)
    (fun a x y => ext L fun q h f => by
      change ((L q h).A.mul i j n e (a • x.val ⟨q,h,f⟩)) (y.val ⟨q,h,f⟩) = _
      rw [map_smul,LinearMap.smul_apply]
      rfl)
    (fun x y y' => ext L fun q h f =>
      map_add ((L q h).A.mul i j n e (x.val ⟨q,h,f⟩)) (y.val ⟨q,h,f⟩) (y'.val ⟨q,h,f⟩))
    (fun a x y => ext L fun q h f =>
      map_smul ((L q h).A.mul i j n e (x.val ⟨q,h,f⟩)) a (y.val ⟨q,h,f⟩))

def algebra : DGA k where
  obj n := ModuleCat.of k (boundary L n)
  d := d L
  dd n x := ext L fun q h f => (L q h).A.dd n (x.val ⟨q,h,f⟩)
  unit := unit L
  closed := ext L fun q h _ => (L q h).A.closed
  mul := mul L
  one_mul i x := ext L fun q h f => (L q h).A.one_mul i (x.val ⟨q,h,f⟩)
  mul_one i x := ext L fun q h f => (L q h).A.mul_one i (x.val ⟨q,h,f⟩)
  comm i j x y := ext L fun q h f =>
    (L q h).A.comm i j (x.val ⟨q,h,f⟩) (y.val ⟨q,h,f⟩)
  assoc i j l x y z := ext L fun q h f =>
    (L q h).A.assoc i j l (x.val ⟨q,h,f⟩) (y.val ⟨q,h,f⟩) (z.val ⟨q,h,f⟩)
  leibniz i j x y := ext L fun q h f =>
    (L q h).A.leibniz i j (x.val ⟨q,h,f⟩) (y.val ⟨q,h,f⟩)

def eval (q : ℕ) (h : q < p) (f : Face q p) : (algebra L).Hom (L q h).A where
  map _ := {
    toFun := fun x => x.val ⟨q,h,f⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  map_d _ _ := rfl
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

end Lower
end Monodromy.PL.DGA
