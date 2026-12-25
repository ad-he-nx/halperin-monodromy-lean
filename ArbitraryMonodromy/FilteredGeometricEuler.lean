module

public import ArbitraryMonodromy.FilteredAbutmentEuler
public import ArbitraryMonodromy.FilteredSerreEuler
public import ArbitraryMonodromy.FilteredTensorSerre

@[expose] public section

/-! The Euler characteristic of an arbitrary Serre fibration over a
simply connected base. No condition on the characteristic of the field
or finite CW hypothesis is needed. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Filtered Module TensorProduct Monodromy.Pure LocalSystems
universe u
variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X)

include h in
theorem finite_total (dx : ∀ p, FiniteDimensional k (H k X p))
    (db : ∀ q, FiniteDimensional k (H k (fibre π b) q)) (n : ℕ) :
    FiniteDimensional k (H k Y n) :=
  (abutment k π (Scalar.L k X) n).finite (bounded k π (Scalar.L k X))
    (fun i => (h.finite_second b dx db i).1)

include h in
theorem euler_total (dx : ∀ p, FiniteDimensional k (H k X p))
    (db : ∀ q, FiniteDimensional k (H k (fibre π b) q))
    (fx : (Function.support (numbers k X)).Finite)
    (fb : (Function.support (numbers k (fibre π b))).Finite) :
    (Function.support (numbers k Y)).Finite ∧
      euler (numbers k Y) = euler (numbers k X) * euler (numbers k (fibre π b)) := by
  let L := Scalar.L k X
  have hd : (T k π).dimension 2 =
      fun i : Index => numbers k X i.1 * numbers k (fibre π b) i.2 :=
    funext fun i => (h.finite_second b dx db i).2
  have hf : (Function.support ((T k π).dimension 2)).Finite := by
    rw [hd]; exact product_support fx fb
  have ha := abutment_euler (abutment k π L) (bounded k π L)
    (fun i => (h.finite_second b dx db i).1) hf
  let G := fun n => ((data k Y).cochains.cohomology.H n).obj ((pullback π).obj L)
  have he : (fun n => finrank k (G n)) = numbers k Y := by
    funext n
    cases n with
    | ofNat i => rfl
    | negSucc i =>
      have : Subsingleton (G (.negSucc i)) := (data k Y).cochains.negative
        (.negSucc i) (by omega) ((pullback π).obj L)
      exact (finrank_zero_iff (R:=k)).mpr this
  change (Function.support (fun n => finrank k (G n))).Finite ∧
    (T k π).pageEuler 2 = euler (fun n => finrank k (G n)) at ha
  rw [he,pageEuler,hd,product_euler fx fb] at ha
  exact ⟨ha.1,ha.2.symm⟩

end Monodromy.Singular.Fib.SerreLifting
