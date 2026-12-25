module

public import ArbitraryMonodromy.FilteredGeneratorLift

@[expose] public section

/-! Pullbacks of commutative differential graded algebras. -/

noncomputable section
namespace Monodromy.PL.DGA.Pullback
variable {k : Type} [Field k] {A B P : DGA k} (a : A.Hom B) (e : P.Hom B)
  {i j l : ℕ}

def compatible (i : ℕ) : Submodule k (A.obj i × P.obj i) where
  carrier := {x | a.map i x.1 = e.map i x.2}
  zero_mem' := by change a.map i 0 = e.map i 0; rw [map_zero,map_zero]
  add_mem' {x y} hx hy := by
    change a.map i (x.1+y.1) = e.map i (x.2+y.2)
    rw [map_add,map_add,hx,hy]
  smul_mem' c x hx := by
    change a.map i (c • x.1) = e.map i (c • x.2)
    rw [map_smul,map_smul,hx]

def δ (i : ℕ) : compatible a e i →ₗ[k] compatible a e (i+1) :=
  (((A.d i).prodMap (P.d i)).comp (compatible a e i).subtype).codRestrict _ (by
    intro x
    change a.map _ (A.d i x.val.1) = e.map _ (P.d i x.val.2)
    rw [a.map_d,e.map_d,x.property])

def product (i j l : ℕ) (h : i+j=l) :
    compatible a e i →ₗ[k] compatible a e j →ₗ[k] compatible a e l :=
  LinearMap.mk₂ k (fun x y =>
    ⟨(A.mul i j l h x.val.1 y.val.1, P.mul i j l h x.val.2 y.val.2),by
      change a.map _ (A.mul _ _ _ _ _ _) = e.map _ (P.mul _ _ _ _ _ _)
      rw [a.map_mul,e.map_mul,x.property,y.property]⟩)
    (fun x y z => Subtype.ext (Prod.ext (LinearMap.map_add₂ _ _ _ _) (LinearMap.map_add₂ _ _ _ _)))
    (fun c x y => Subtype.ext (Prod.ext (LinearMap.map_smul₂ _ _ _ _) (LinearMap.map_smul₂ _ _ _ _)))
    (fun x y z => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)))
    (fun c x y => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)))

def algebra : DGA k where
  obj n := ModuleCat.of k (compatible a e n)
  d := δ a e
  dd i _ := Subtype.ext (Prod.ext (A.dd i _) (P.dd i _))
  unit := ⟨(A.unit,P.unit),a.map_unit.trans e.map_unit.symm⟩
  closed := Subtype.ext (Prod.ext A.closed P.closed)
  mul := product a e
  one_mul i _ := Subtype.ext (Prod.ext (A.one_mul i _) (P.one_mul i _))
  mul_one i _ := Subtype.ext (Prod.ext (A.mul_one i _) (P.mul_one i _))
  comm i j _ _ := Subtype.ext (Prod.ext (A.comm i j _ _) (P.comm i j _ _))
  assoc i j l _ _ _ := Subtype.ext (Prod.ext (A.assoc i j l _ _ _) (P.assoc i j l _ _ _))
  leibniz i j _ _ := Subtype.ext (Prod.ext (A.leibniz i j _ _) (P.leibniz i j _ _))

def fst : (algebra a e).Hom A where
  map i := (LinearMap.fst k _ _).comp (compatible a e i).subtype
  map_unit := rfl
  map_d _ _ := rfl
  map_mul _ _ _ _ _ _ := rfl

def snd : (algebra a e).Hom P where
  map i := (LinearMap.snd k _ _).comp (compatible a e i).subtype
  map_unit := rfl
  map_d _ _ := rfl
  map_mul _ _ _ _ _ _ := rfl

lemma ext {x y : (algebra a e).obj i} (h : (fst a e).map i x = (fst a e).map i y)
    (g : (snd a e).map i x = (snd a e).map i y) : x = y := Subtype.ext (Prod.ext h g)

lemma square (x : (algebra a e).obj i) :
    a.map i ((fst a e).map i x) = e.map i ((snd a e).map i x) := x.property

def pair (x : A.obj i) (y : P.obj i) (h : a.map i x = e.map i y) :
    (algebra a e).obj i := ⟨(x,y),h⟩

end Monodromy.PL.DGA.Pullback

