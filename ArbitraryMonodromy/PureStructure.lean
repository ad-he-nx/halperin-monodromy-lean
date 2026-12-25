module

public import ArbitraryMonodromy.PureEuler
public import ArbitraryMonodromy.DescendPureMap

@[expose] public section

/-! Positive Euler characteristic gives a complete intersection for a graded algebra calculated by the pure model. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

variable [Fintype ι]

theorem Weights.weighted (H : Weights w F) [FiniteDimensional k (S ⧸ relations F)]
    (full : Full F) (size : F.length = Fintype.card ι) :
    WeightedCI (piece w (relations F)) :=
  WeightedCI.quotient H.positive (fun _ hx => by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,H.homogeneous f hf⟩)
    (H.regular full size) (by rwa [List.length_map])

variable {B : Type v} [Ring B] [Algebra k B] [FiniteDimensional k B]
    {V : ℤ → Submodule k B} [GradedAlgebra V]

theorem Weights.dimensions (H : Weights w F)
    (comparison : ∀ i, finrank k (V i) = pureNumbers w F i)
    (pos : 0 < euler (fun i => finrank k (V i))) :
    Full F ∧ F.length = Fintype.card ι ∧
      ∀ i, finrank k (V i) = Hilbert.dim w (relations F) i := by
  have he : (fun i => finrank k (V i)) = pureNumbers w F := funext comparison
  have hf := finite_support V
  rw [he] at hf pos
  have size := H.length hf pos
  have full : Full F := powers (V := V) H.positive
    (fun d => (H.le_numbers d).trans_eq (comparison d).symm)
  exact ⟨full,size,fun i => (comparison i).trans (H.numbers full size i)⟩

/-- Polynomial cycles with the specified boundary ideal and the cohomology
dimensions calculated by the pure complex suffice. No choice of generators
for positive exterior homology enters the conclusion. -/
theorem pure_structure {A : Type v} [CommRing A] [Algebra k A] [FiniteDimensional k A]
    {W : ℤ → Submodule k A} [GradedAlgebra W]
    (H : Weights w F) (polynomial : S →ₐ[k] A)
    (ker : RingHom.ker polynomial.toRingHom = relations F)
    (gr : ∀ d z, IsWeightedHomogeneous w z d → polynomial z ∈ W d)
    (comparison : ∀ i, finrank k (W i) = pureNumbers w F i)
    (pos : 0 < euler (fun i => finrank k (W i))) :
    WeightedCI W ∧ ∀ i, Odd i → W i = ⊥ := by
  obtain ⟨full,size,hd⟩ := H.dimensions comparison pos
  refine ⟨⟨inferInstance,ι,inferInstance,w,F.map Prod.fst,H.positive,?_,
    H.regular full size,by rwa [List.length_map],
    ⟨gradedIso polynomial ker gr H.positive hd⟩⟩,odd_vanish H.positive H.even hd⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact ⟨_,H.homogeneous g hg⟩


end Monodromy.Pure
