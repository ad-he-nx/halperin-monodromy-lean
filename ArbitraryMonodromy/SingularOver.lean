module

public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! The fibre of a map and the total space over a test map. A class on
the latter restricts to compatible classes over all points of the test
space. In particular these restrictions are equal along any path on
which the test map is constant. -/

noncomputable section
namespace Monodromy.Singular.Fib
open scoped unitInterval
universe u v r w z
variable {k : Type u} [Field k] {E : Type r} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {T : Type w} [TopologicalSpace T]
    {U : Type z} [TopologicalSpace U] (π : C(E,X))

abbrev fibre (a : X) := {e : E // π e = a}

abbrev Over (g : C(T,X)) := {p : T × E // π p.2 = g p.1}

def incl (g : C(T,X)) (t : T) {a : X} (h : g t = a) :
    C(fibre π a,Over π g) where
  toFun e := ⟨(t,e.val),e.property.trans h.symm⟩

def lift (g : C(T,X)) (f : C(U,X)) (r : C(U,T)) (h : ∀ t, g (r t) = f t) :
    C(Over π f,Over π g) where
  toFun p := ⟨(r p.val.1,p.val.2),p.property.trans (h _).symm⟩

lemma incl_lift (g : C(T,X)) (f : C(U,X)) (r : C(U,T)) (h : ∀ t, g (r t) = f t)
    (t : U) {a : X} (e : f t = a) :
    (lift π g f r h).comp (incl π f t e) = incl π g (r t) ((h t).trans e) := rfl

variable {π} {n : ℕ}

lemma restrict_lift (g : C(T,X)) (f : C(U,X)) (r : C(U,T)) (h : ∀ t, g (r t) = f t)
    (t : U) {a : X} (e : f t = a) (x : H k (Over π g) n) :
    mapH k (incl π f t e) n (mapH k (lift π g f r h) n x) =
      mapH k (incl π g (r t) ((h t).trans e)) n x := by
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,incl_lift]

lemma restrict_eq (g : C(T,X)) {t t' : T} (h : t = t') {a : X} (e : g t = a)
    (e' : g t' = a) (x : H k (Over π g) n) :
    mapH k (incl π g t e) n x = mapH k (incl π g t' e') n x := by
  subst t'
  rfl

lemma restrict_constant (g : C(T,X)) (r : C(I,T)) {a : X} (h : ∀ s, g (r s) = a)
    (x : H k (Over π g) n) :
    mapH k (incl π g (r 0) (h 0)) n x = mapH k (incl π g (r 1) (h 1)) n x := by
  apply LinearMap.congr_fun
  apply induce_homotopic
  exact ⟨{
    toFun p := ⟨(r p.1,p.2.val),p.2.property.trans (h _).symm⟩
    map_zero_left _ := rfl
    map_one_left _ := rfl
  }⟩

/-- Only the interval and the square enter construction of the transport. -/
structure Condition (k : Type u) [Field k] (π : C(E,X)) : Prop where
  line : ∀ (g : C(I,X)) (t : I) (n : ℕ),
    Function.Bijective (mapH k (incl π g t rfl) n)
  square : ∀ (g : C(I × I,X)) (t : I × I) (n : ℕ),
    Function.Surjective (mapH k (incl π g t rfl) n)

namespace Condition
variable (h : Condition k π) {a b : X}

include h in
lemma line_at (g : C(I,X)) (t : I) (e : g t = a) (n : ℕ) :
    Function.Bijective (mapH k (incl π g t e) n) := by
  subst a
  exact h.line g t n

include h in
lemma square_at (g : C(I × I,X)) (t : I × I) (e : g t = a) (n : ℕ) :
    Function.Surjective (mapH k (incl π g t e) n) := by
  subst a
  exact h.square g t n

def transport (p : Path a b) (n : ℕ) : H k (fibre π a) n ≃ₗ[k] H k (fibre π b) n :=
  (LinearEquiv.ofBijective _ (h.line_at p.toContinuousMap 0 p.source n)).symm.trans
    (LinearEquiv.ofBijective _ (h.line_at p.toContinuousMap 1 p.target n))

lemma transport_restrict (p : Path a b) (x : H k (Over π p.toContinuousMap) n) :
    h.transport p n (mapH k (incl π p.toContinuousMap 0 p.source) n x) =
      mapH k (incl π p.toContinuousMap 1 p.target) n x := by
  unfold transport
  rw [LinearEquiv.trans_apply]
  exact congrArg (mapH k (incl π p.toContinuousMap 1 p.target) n)
    ((LinearEquiv.ofBijective _ (h.line_at p.toContinuousMap 0 p.source n)).symm_apply_apply x)

lemma transport_lift (g : C(T,X)) (p : Path a b) (r : C(I,T)) (e : ∀ t, g (r t) = p t)
    (x : H k (Over π g) n) :
    h.transport p n (mapH k (incl π g (r 0) ((e 0).trans p.source)) n x) =
      mapH k (incl π g (r 1) ((e 1).trans p.target)) n x := by
  rw [← restrict_lift g p.toContinuousMap r e 0 p.source,transport_restrict,
    restrict_lift]

lemma transport_cup (p : Path a b) {i j : ℕ} (x : H k (fibre π a) i)
    (y : H k (fibre π a) j) :
    h.transport p (i+j) (cupH x y) = cupH (h.transport p i x) (h.transport p j y) := by
  obtain ⟨x,rfl⟩ := (h.line_at p.toContinuousMap 0 p.source i).2 x
  obtain ⟨y,rfl⟩ := (h.line_at p.toContinuousMap 0 p.source j).2 y
  rw [← mapH_cup,transport_restrict,transport_restrict,transport_restrict,mapH_cup]

end Condition
end Monodromy.Singular.Fib
