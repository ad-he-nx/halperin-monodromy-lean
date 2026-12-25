module

public import ArbitraryMonodromy.FilteredGeometricEdge

@[expose] public section

/-! Specialization of the arbitrary-coefficient edge theorem to scalar
cohomology, with the geometric transport on the right-hand side. -/

noncomputable section
namespace Monodromy.Singular.Lift.Calculation
open LocalSystems CategoryTheory Vertical
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {A : FundamentalGroupoid X → Type u}
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] (C : Calculation k π A)
    [∀ x, FiniteDimensional k (A x)]

open TensorProduct

abbrev scalar (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  constant X (ModuleCat.of k k)

lemma trivial_scalar (π : ContinuousMap Y X) (n : ℕ) (b : X)
    (a : Singular.H k (Fib.fibre π b) n) :
    trivialH π (scalar k X) n b a = a := by
  have he : (Vertical.trivial π (scalar k X) b).hom =
      𝟙 (constant (fiber π b) (ModuleCat.of k k)) := by
    apply NatTrans.ext
    funext y
    rw [trivial_app]
    rfl
  change (Singular.D k _).change n (Vertical.trivial π (scalar k X) b).hom a = a
  erw [he,CochainData.change_id]
  rfl

lemma scalar_extend (n : ℕ) (a : Singular.H k Y n) :
    UCT.extend Y n k ((1 : k) ⊗ₜ[k] a) = a := by
  have he : UCT.times (k := k) (1 : k) = LinearMap.id :=
    LinearMap.ext fun c => mul_one c
  rw [UCT.extend_tmul,he,UCT.hom_id,LinearMap.id_apply]

def scalarRow (n : ℕ) (b : X) :
    (C.F.row (scalar k X) n).obj ⟨b⟩ ≃ₗ[k] Singular.H k (Fib.fibre π b) n :=
  C.B.rowEquiv C.h (scalar k X) n ⟨b⟩

lemma scalarRow_tmul (n : ℕ) (b : X) (a : Singular.H k (Fib.fibre π b) n) :
    C.scalarRow n b ((1 : k) ⊗ₜ[k] (C.B ⟨b⟩).degree n a) = a :=
  (C.B.rowEquiv_tmul C.h (scalar k X) n ⟨b⟩ (1 : k) a).trans (scalar_extend n a)

lemma scalarRow_move (n : ℕ) (b : X) (g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b)
    (a : (C.F.row (scalar k X) n).obj ⟨b⟩) :
    C.scalarRow n b (((C.F.row (scalar k X) n).map g).hom a) = C.h.move g n (C.scalarRow n b a) := by
  obtain ⟨x,rfl⟩ : ∃ x, a = (1 : k) ⊗ₜ[k] (C.B ⟨b⟩).degree n x :=
    ⟨C.scalarRow n b a,(C.scalarRow n b).injective (C.scalarRow_tmul n b _).symm⟩
  erw [C.scalarRow_tmul n b x]
  exact (C.B.rowEquiv_transport_tmul C.h (scalar k X) g n (1 : k) x).trans (scalar_extend _ _)

def scalarEdge (n : ℕ) (b : X) :
    (complex k π (scalar k X)).E 2 (ind n) →ₗ[k] Singular.H k (Fib.fibre π b) n :=
  (C.scalarRow n b).toLinearMap.comp (C.atFibre (scalar k X) n b)

lemma scalarEdge_eval (n : ℕ) (b : X) (z : (complex k π (scalar k X)).E 2 (ind n)) :
    C.scalarEdge n b z = embed π (r := 2) (by decide) (scalar k X) n z b :=
  (C.column_restrict (scalar k X) n z b).trans (trivial_scalar π n b _)

def invariant (n : ℕ) (b : X) (a : Singular.H k (Fib.fibre π b) n) : Prop :=
  ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b, C.h.move g n a = a

lemma scalarRow_fixed (n : ℕ) (b : X) (a : (C.F.row (scalar k X) n).obj ⟨b⟩) :
    fixed (C.F.row (scalar k X) n) b a ↔ C.invariant n b (C.scalarRow n b a) := by
  constructor
  · intro h g
    rw [← C.scalarRow_move n b g a,h g]
  · intro h g
    exact (C.scalarRow n b).injective ((C.scalarRow_move n b g a).trans (h g))

variable [PathConnectedSpace X]

lemma scalarEdge_injective (n : ℕ) (b : X) : Function.Injective (C.scalarEdge n b) :=
  (C.scalarRow n b).injective.comp (C.atFibre_injective _ _ _)

lemma scalarEdge_range (n : ℕ) (b : X) (a : Singular.H k (Fib.fibre π b) n) :
    a ∈ LinearMap.range (C.scalarEdge n b) ↔ C.invariant n b a := by
  obtain ⟨w,rfl⟩ := (C.scalarRow n b).surjective a
  rw [← scalarRow_fixed,← atFibre_range]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,(C.scalarRow n b).injective hz⟩,
    fun ⟨z,hz⟩ => ⟨z,congrArg (C.scalarRow n b) hz⟩⟩

theorem scalar_invariant_cycles (collapse : Pages.Collapse (sequence k π).obj)
    (n : ℕ) (b : X) (a : Singular.H k (Fib.fibre π b) n) :
    a ∈ LinearMap.range (mapH k (inc π b) n) ↔ C.invariant n b a := by
  obtain ⟨w,rfl⟩ := (C.scalarRow n b).surjective a
  rw [← scalarRow_fixed,← C.invariant_cycles collapse]
  exact exists_congr fun y => (congrArg (· = C.scalarRow n b w)
    (trivial_scalar π n b (mapH k (inc π b) n y))).symm.to_iff

end Monodromy.Singular.Lift.Calculation
