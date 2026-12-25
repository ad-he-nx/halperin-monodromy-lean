module

public import ArbitraryMonodromy.FilteredComparisonCup

@[expose] public section

/-! The canonical comparison is natural in the space and preserves
the distinguished unit. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Type} [TopologicalSpace X]

variable {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
variable (A : Diagram k) (f : C(X,Y))

def pullForm (n : ℕ) : A.forms Y n →ₗ[k] A.forms X n where
  toFun x := ⟨fun p s => x.val p (f.comp s),fun g s => x.property g (f.comp s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullSection (n : ℕ) : A.sections Y n →ₗ[k] A.sections X n := A.pullForm f n

lemma pullSection_d (x : A.sections Y n) :
    A.secD X n (A.pullSection f n x) = A.pullSection f (n+1) (A.secD Y n x) := rfl

def pullCycle (n : ℕ) : A.Z Y n →ₗ[k] A.Z X n :=
  ((A.pullSection f n).comp (A.Z Y n).subtype).codRestrict _ (by
    intro x
    change A.secD X n (A.pullSection f n x.val) = 0
    rw [A.pullSection_d,show A.secD Y n x.val = 0 from x.property,map_zero])

lemma pullCycle_apply (x : A.Z Y n) (p : ℕ) (s : Simplex X p) :
    (A.pullCycle f n x).val.val p s = x.val.val p (f.comp s) := rfl

lemma pull_boundaries (n : ℕ) :
    A.boundaries Y n ≤ (A.boundaries X n).comap (A.pullCycle f n) := by
  cases n with
  | zero => rw [boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨A.pullSection f n y,rfl⟩

def pull (n : ℕ) : A.H Y n →ₗ[k] A.H X n :=
  (A.boundaries Y n).mapQ (A.boundaries X n) (A.pullCycle f n) (A.pull_boundaries f n)

lemma pull_toH (x : A.Z Y n) :
    A.pull f n (A.toH Y n x) = A.toH X n (A.pullCycle f n x) := rfl

lemma pull_id (x : A.H X n) : A.pull (ContinuousMap.id X) n x = x := by
  obtain ⟨x,rfl⟩ := A.onto X n x
  rfl

lemma pull_comp (g : C(Y,W)) (x : A.H W n) :
    A.pull (g.comp f) n x = A.pull f n (A.pull g n x) := by
  obtain ⟨x,rfl⟩ := A.onto W n x
  rfl

variable {A}

theorem Product.pull_cup (P : Product A) (x : A.H Y i) (y : A.H Y j) :
    A.pull f (i+j) (P.cup Y i j x y) = P.cup X i j (A.pull f i x) (A.pull f j y) := by
  obtain ⟨x,rfl⟩ := A.onto Y i x
  obtain ⟨y,rfl⟩ := A.onto Y j y
  rfl

theorem Map.natural_space (F : Map A B) (x : A.H Y n) :
    F.hom X n (A.pull f n x) = B.pull f n (F.hom Y n x) := by
  obtain ⟨x,rfl⟩ := A.onto Y n x
  rfl

theorem equivalence_natural (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p)
    (b : Extend B) (g : C(X,Y)) (x : A.H Y n) :
    equivalence C a D b X n (A.pull g n x) = B.pull g n (equivalence C a D b Y n x) :=
  (comparison C b).natural_space g x

section
variable (A : Diagram k) (X : Type) [TopologicalSpace X]

def unitCycle : A.Z X 0 :=
  ⟨⟨fun p _ => A.unit p,fun f _ => A.res_unit f⟩,
    Subtype.ext (funext fun p => funext fun _ => A.closed p)⟩

def one : A.H X 0 := A.toH X 0 (A.unitCycle X)

lemma pull_one (g : C(X,Y)) : A.pull g 0 (A.one Y) = A.one X := rfl

variable {A}

lemma Map.hom_one (F : Map A B) : F.hom X 0 (A.one X) = B.one X := by
  have he : F.onCycles X 0 (A.unitCycle X) = B.unitCycle X :=
    Subtype.ext (Subtype.ext (funext fun p => funext fun _ => (F.valid p).unit))
  exact congrArg (B.toH X 0) he

end

theorem equivalence_one (C : ∀ p, Contract A p) (a : Extend A) (D : ∀ p, Contract B p)
    (b : Extend B) (X : Type) [TopologicalSpace X] :
    equivalence C a D b X 0 (A.one X) = B.one X :=
  (comparison C b).hom_one X

end Diagram
end Monodromy.PL
