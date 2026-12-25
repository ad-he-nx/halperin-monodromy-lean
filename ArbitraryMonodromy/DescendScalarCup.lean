module

public import ArbitraryMonodromy.SingularModel
public import Mathlib.Algebra.DirectSum.Algebra

@[expose] public section

/-! The two possible parenthesizations of the Alexander–Whitney
product evaluate on the same three consecutive faces. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y] {i j l n : ℕ}


abbrev scalarProduct (e : i+j=n) : H k Y i →ₗ[k] H k Y j →ₗ[k] H k Y n :=
  (D k Y).natCup (scalarPair k Y) i j n e

lemma consecutive (e : i+j+l=n) (e' : i+(j+l)=n) :
    (front e).comp (front (show i+j=i+j from rfl)) = front e' ∧
    (front e).comp (back (show i+j=i+j from rfl)) =
      (back e').comp (front (show j+l=j+l from rfl)) ∧
    back e = (back e').comp (back (show j+l=j+l from rfl)) := by
  refine ⟨?_,?_,?_⟩ <;> ext x
  · rfl
  · rfl
  · exact Nat.add_assoc _ _ _

lemma scalarProduct_assoc (e : i+j+l=n) (e' : i+(j+l)=n)
    (x : H k Y i) (y : H k Y j) (z : H k Y l) :
    scalarProduct e (cupH x y) z = scalarProduct e' x (cupH y z) := by
  let V := constant Y (ModuleCat.of k k)
  obtain ⟨x,rfl⟩ := (D k Y).onto i V x
  obtain ⟨y,rfl⟩ := (D k Y).onto j V y
  obtain ⟨z,rfl⟩ := (D k Y).onto l V z
  unfold scalarProduct cupH
  rw [CochainData.natCup_toH,CochainData.natCup_toH,CochainData.natCup_toH,
    CochainData.natCup_toH]
  apply congrArg ((D k Y).toH n _)
  apply Subtype.ext
  funext σ
  let X : Simplex Y i → k := x.val
  let Y' : Simplex Y j → k := y.val
  let Z : Simplex Y l → k := z.val
  let a := (show i+j=i+j from rfl)
  let b := (show j+l=j+l from rfl)
  change X ((σ.comp (onDelta (front e))).comp (onDelta (front a))) *
      Y' ((σ.comp (onDelta (front e))).comp (onDelta (back a))) *
      Z (σ.comp (onDelta (back e))) =
    X (σ.comp (onDelta (front e'))) *
      (Y' ((σ.comp (onDelta (back e'))).comp (onDelta (front b))) *
       Z ((σ.comp (onDelta (back e'))).comp (onDelta (back b))))
  obtain ⟨f,g,h⟩ := consecutive e e'
  simp only [ContinuousMap.comp_assoc,← onDelta_comp,f,g,h,mul_assoc]

def scalarUnit (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :
    Global (constant Y (ModuleCat.of k k)) := ⟨fun _ => (1 : k),fun _ => rfl⟩

def oneH (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] : H k Y 0 :=
  (D k Y).sectionClass (scalarUnit k Y)

lemma scalarProduct_left (x : H k Y n) :
    scalarProduct (Nat.zero_add n) (oneH k Y) x = x := by
  have E : (scalarPair k Y).left (scalarUnit k Y) = 𝟙 _ := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change k at v
    exact one_mul v
  rw [scalarProduct,oneH,CochainData.natCup_left,E,CochainData.change_id,LinearMap.id_apply]

lemma scalarProduct_right (x : H k Y n) :
    scalarProduct (Nat.add_zero n) x (oneH k Y) = x := by
  have E : (scalarPair k Y).right (scalarUnit k Y) = 𝟙 _ := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change k at v
    exact mul_one v
  rw [scalarProduct,oneH,CochainData.natCup_right,E,CochainData.change_id,LinearMap.id_apply]

end Monodromy.Singular.Fib
