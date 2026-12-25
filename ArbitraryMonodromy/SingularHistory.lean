module

public import ArbitraryMonodromy.SingularTorusMonodromy

@[expose] public section

/-! A topological model for the homotopy inverse limit of a bilateral
sequence of spaces. A point consists of values at the integers together
with a path from the image of each value to the next value. The shift
is always a homeomorphism, even if the input is not. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open scoped unitInterval
universe u
variable {Z : Type u} [TopologicalSpace Z] (f : C(Z,Z))

abbrev Bridge := {b : Z × C(I,Z) // b.2 0 = f b.1}

namespace Bridge

def p : C(Bridge f,Z) := ⟨fun b => b.val.1,by fun_prop⟩
def arc : C(Bridge f,C(I,Z)) := ⟨fun b => b.val.2,by fun_prop⟩
def q : C(Bridge f,Z) := ⟨fun b => arc f b 1,by fun_prop⟩

lemma arc_source (b : Bridge f) : arc f b 0 = f (p f b) := b.property
lemma arc_target (b : Bridge f) : arc f b 1 = q f b := rfl

lemma ext {a b : Bridge f} (hp : p f a = p f b) (ha : ∀ t, arc f a t = arc f b t) :
    a = b :=
  Subtype.ext (Prod.ext hp (ContinuousMap.ext ha))

end Bridge
open Bridge

abbrev History := {b : ℤ → Bridge f // ∀ j, q f (b j) = p f (b (j+1))}

def piece (j : ℤ) : C(History f,Bridge f) := ⟨fun b => b.val j,(continuous_apply j).comp continuous_subtypeVal⟩

lemma match_piece (b : History f) (j : ℤ) :
    q f (piece f j b) = p f (piece f (j+1) b) :=
  b.property j

def eval : C(History f,Z) := (p f).comp (piece f 0)

def shift : History f ≃ₜ History f where
  toFun b := ⟨fun j => b.val (j+1),fun j => b.property (j+1)⟩
  invFun b := ⟨fun j => b.val (j-1),fun j => by simpa using b.property (j-1)⟩
  left_inv b := Subtype.ext (funext fun j => by simp)
  right_inv b := Subtype.ext (funext fun j => by simp)
  continuous_toFun := (continuous_pi fun j => (piece f (j+1)).continuous).subtype_mk _
  continuous_invFun := (continuous_pi fun j => (piece f (j-1)).continuous).subtype_mk _

def intertwine : ContinuousMap.Homotopy (f.comp (eval f))
    ((eval f).comp (shift f).toContinuousMap) where
  toFun y := arc f (piece f 0 y.2) y.1
  continuous_toFun := by fun_prop
  map_zero_left b := arc_source f (piece f 0 b)
  map_one_left b := match_piece f b 0

end Monodromy.Singular.MappingTorus
