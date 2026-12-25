module

public import ArbitraryMonodromy.FilteredGeometricEuler
public import ArbitraryMonodromy.FilteredRankBound

@[expose] public section

/-! The coefficientwise Poincaré series inequality for a Serre
fibration and its equality criterion. Equality is equivalent to
collapse with scalar coefficients. Finiteness is needed only in
each degree. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Filtered Module Monodromy.Pure LocalSystems CategoryTheory
universe u
variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X)

def convolution (k : Type u) [Field k] (π : C(Y,X)) (b : X) (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n+1), finrank k (H k X p) * finrank k (H k (fibre π b) (n-p))

abbrev scalarCollapse (k : Type u) [Field k] (π : C(Y,X)) :=
  Pages.Collapse (family (fun _ : Unit => T k π))

omit [SimplyConnectedSpace X] in
lemma scalar_of_collapse (c : Pages.Collapse (sequence k π).obj) : scalarCollapse k π :=
  fun _ => c (Scalar.L k X)

variable (dx : ∀ p, FiniteDimensional k (H k X p))
    (db : ∀ q, FiniteDimensional k (H k (fibre π b) q))

local notation "W" => abutment k π (Scalar.L k X)
local notation "Bound" => bounded k π (Scalar.L k X)
local notation "A" => T k π

include h dx db

lemma convolution_eq (n : ℕ) :
    convolution k π b n = ∑ p ∈ Finset.range (n+1), (A).dimension 2 (p,(n:ℤ)-p) := by
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_range.mp hp
  rw [(h.finite_second b dx db _).2]
  simp only [show (n:ℤ) - p = ↑(n-p) by omega]
  rfl

lemma sum_total (n : ℕ) :
    finrank k (H k Y n) =
      ∑ p ∈ Finset.range (n+1), finrank k (((W) n).Gr p) := by
  have := ((W) n).finite (Bound) (fun i => (h.finite_second b dx db i).1)
  exact (Abutment.sum_gr_nat (Bound) ((W) n)).symm

theorem betti_le (n : ℕ) : finrank k (H k Y n) ≤ convolution k π b n := by
  rw [h.convolution_eq b dx db,h.sum_total b dx db]
  exact Finset.sum_le_sum (fun p _ => ((W) n).grade_le (Bound) p (h.finite_second b dx db _).1)

theorem betti_eq (c : scalarCollapse k π) (n : ℕ) : finrank k (H k Y n) = convolution k π b n := by
  rw [h.convolution_eq b dx db,h.sum_total b dx db]
  exact Finset.sum_congr rfl (fun p _ => Abutment.collapse_rank (B:=fun _ : Unit => A)
    (j:=()) ((W) n) (Bound) c p)

lemma outgoing_zero (n : ℕ) (e : finrank k (H k Y n) = convolution k π b n)
    (p : ℕ) (hp : p ≤ n) (r : ℤ) (hr : 2 ≤ r) : (A).outMap r (p,(n:ℤ)-p) = 0 := by
  rw [h.convolution_eq b dx db,h.sum_total b dx db] at e
  apply ((W) n).equal_quiet (Bound) p (h.finite_second b dx db _).1 _ hr
  exact (Finset.sum_eq_sum_iff_of_le (fun (i : ℕ) (_ : i ∈ Finset.range (n+1)) =>
    ((W) n).grade_le (Bound) i (h.finite_second b dx db _).1)).mp e p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))

theorem collapse_iff_betti : scalarCollapse k π ↔
    ∀ n : ℕ, finrank k (H k Y n) = convolution k π b n := by
  refine ⟨h.betti_eq b dx db,?_⟩
  intro e _ r hr i j
  change (A).arrow r i j = 0
  by_cases he : Rel r i j
  · rw [(A).arrow_eq he]
    have hz : (A).outMap r i = 0 := by
      obtain ⟨p,q⟩ := i
      by_cases hh : p < 0 ∨ q < 0
      · have := outside π k r p q hh
        exact LinearMap.ext (fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero])
      obtain ⟨p,rfl⟩ : ∃ a : ℕ, p = a := ⟨p.toNat,by omega⟩
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, q = (n:ℤ)-p := ⟨p+q.toNat,by omega⟩
      exact h.outgoing_zero b dx db n (e n) p (by omega) r hr
    subst j
    exact ModuleCat.hom_ext hz
  · exact dite_eq_right he

theorem betti_of_collapse (c : Pages.Collapse (sequence k π).obj) (n : ℕ) :
    finrank k (H k Y n) =
      ∑ p ∈ Finset.range (n+1), finrank k (H k X p) * finrank k (H k (fibre π b) (n-p)) :=
  h.betti_eq b dx db (scalar_of_collapse c) n

end Monodromy.Singular.Fib.SerreLifting
