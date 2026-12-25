module

public import ArbitraryMonodromy.SingularGeneratorFinite

@[expose] public section

/-! Forgetting the differential. A graded map lifts to a differential
graded map into the algebra of pairs, by including a formal derivative.
This proves the free extension property without the chain map condition. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B C : DGA k} {n i j l : ℕ}

structure GradedHom (A B : DGA k) where
  map (i : ℕ) : A.obj i →ₗ[k] B.obj i
  map_unit : map 0 A.unit = B.unit
  map_mul (i j n : ℕ) (e : i+j=n) (x : A.obj i) (y : A.obj j) :
    map n (A.mul i j n e x y) = B.mul i j n e (map i x) (map j y)

def Hom.graded (f : A.Hom B) : A.GradedHom B := ⟨f.map,f.map_unit,f.map_mul⟩

namespace GradedHom

def id (A : DGA k) : A.GradedHom A := (Hom.id A).graded

def comp (g : B.GradedHom C) (f : A.GradedHom B) : A.GradedHom C where
  map i := (g.map i).comp (f.map i)
  map_unit := (congrArg (g.map _) f.map_unit).trans g.map_unit
  map_mul _ _ _ e x y :=
    (congrArg (g.map _) (f.map_mul _ _ _ e x y)).trans (g.map_mul _ _ _ e _ _)

def jetLift (f : A.GradedHom B) : A.Hom B.jet where
  map i := (f.map i).prod ((f.map (i+1)).comp (A.d i))
  map_d i a := Prod.ext rfl (by
    change f.map (i+2) (A.d (i+1) (A.d i a)) = 0
    rw [A.dd,map_zero])
  map_unit := Prod.ext f.map_unit (by
    change f.map 1 (A.d 0 A.unit) = 0
    rw [A.closed,map_zero])
  map_mul i j l e x y := by
    subst l
    apply Prod.ext (f.map_mul i j _ rfl x y)
    change f.map (i+j+1) (A.d (i+j) _) =
      B.mul (i+1) j _ _ (f.map (i+1) (A.d i x)) (f.map j y) +
        (-1:k)^i • B.mul i (j+1) _ _ (f.map i x) (f.map (j+1) (A.d j y))
    rw [A.leibniz,map_add,map_smul,f.map_mul,f.map_mul]

def forgetJet (B : DGA k) : B.jet.GradedHom B where
  map _ := LinearMap.fst k _ _
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

variable (f : A.GradedHom B) (G : A.Generators n) (g : G.V →ₗ[k] B.obj n)

def test : G.Test where
  T := B.jet
  base := f.jetLift
  image := g.prod ((f.map (n+1)).comp G.δ)
  differential v := Prod.ext rfl (by
    change (0 : B.obj (n+2)) = f.map (n+2) (A.d (n+1) (G.δ v))
    rw [G.closed,map_zero])

def extend : G.adjoin.GradedHom B := (forgetJet B).comp (f.test G g).lift.graded

lemma extend_old (x : A.obj i) :
    (f.extend G g).map i (G.incl.map i x) = f.map i x := rfl

lemma extend_new (x : G.V) :
    (f.extend G g).map n (G.generator x) = g x := rfl

end GradedHom
end Monodromy.PL.DGA
