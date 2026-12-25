module

public import ArbitraryMonodromy.ColumnDifferential

@[expose] public section

/-! Theorems 1 and 5 reduced to standard Serre spectral sequence data.

The family is indexed by every representation of the base group. The
E₂ identifications are given once. On odd pages reached after zero
differentials we need the Leibniz rule with classes in base degree zero.
The column differential in this rule is constructed from the input
spectral sequence. There is no additional differential to specify.
-/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module Pages
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}

/-- The two consequences of the standard cup product used here.
When one class is invariant the product is induced by evaluation on that
class. The sign of the second summand is included in cupD. -/
structure Products (B : SecondPage p E) (h : Previous E n) where
  cupD : ∀ a {M N R} (_ : Pair M N R),
    Col P B.H a M →ₗ[k] Col P B.H (0+number n) N →ₗ[k] Col P B.H (a+number n) R
  cupD_zero : ∀ {M N R} (b : Pair M N R) (u : Fixed (total P M)) y,
    cupD 0 b (B.cl u) y = ((B.H (0+number n)).map (b.left P u)).hom y
  leibniz : ∀ a {M N R} (b : Pair M N R) x (v : Fixed (total P N)),
    B.differential h a R (((B.H a).map (b.right P v)).hom x) =
      ((B.H (a+number n)).map (b.right P v)).hom (B.differential h a M x) +
        cupD a b x (B.differential h 0 N (B.cl v))

def Products.rules {B : SecondPage p E} {h : Previous E n} (C : Products B h) :
    Rules.{u,v,w} p (number n) where
  H := B.H
  additive := B.additive
  cl := B.cl
  cl_map := B.cl_map
  d := B.differential h
  natural := B.coeff_differential h
  bidegree := B.bidegree h
  cupD := C.cupD
  cupD_zero := C.cupD_zero
  leibniz := C.leibniz

def Leibniz (B : SecondPage p E) : Prop :=
  ∀ (n : ℕ), Odd (number n) → ∀ h : Previous E n, Nonempty (Products B h)

/-- The simultaneous collapse argument, using the full algebra theorem
and the E₂ identification. Neither even page support nor any equations
involving universal classes need to be supplied. -/
theorem collapse (B : SecondPage p E) (prod : Leibniz B) (H : WeightedCI P.grade)
    (even : ∀ i, Odd i → P.grade i = ⊥) (field : FieldRange k A) : Collapse E := by
  have := H.finite
  apply collapse_of_quiet
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Int.even_or_odd (number n) with he | ho
    · exact parity (B.even_rows H even) n he
    · obtain ⟨C⟩ := prod n ho ih
      have hr := ge_two n
      exact B.quiet_of_zero ih (C.rules.zero H hr (P.split_defect H field (by omega)))

theorem rational [CharZero k] (B : SecondPage p E) (prod : Leibniz B)
    (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥) : Collapse E :=
  collapse B prod H even (.inl inferInstance)

theorem finite_field [Finite k] (q : ℕ) [CharP k q] [hq : Fact q.Prime]
    (dim : finrank k A < q) (B : SecondPage p E) (prod : Leibniz B)
    (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥) : Collapse E :=
  collapse B prod H even (.inr ⟨q,hq.out,inferInstance,inferInstance,dim⟩)

end Monodromy.Coefficients
