module

public import ArbitraryMonodromy.FixedMatrix
public import ArbitraryMonodromy.RationalRepresentations

@[expose] public section

/-!
Corollary 3 for rational forms. Start with representations of the group
of geometric points, and bases in which the joint action is Galois-stable.
A map defined over k has a retraction with entries in k which intertwines
the action of every geometric point.
-/

noncomputable section
namespace Monodromy
open Module CategoryTheory Descent Transfer
universe u v w z b
variable {k : Type v} [Field k] {K : Type u} [Field K] [CharZero K]
    [Algebra k K] [IsGalois k K]
    {A : Type w} [CommRing A] [Algebra K A] {V : ℤ → Submodule K A}
    {G : Type b} [Group G]
    {X Y : Rep.{z} K G} [FiniteDimensional K X] [FiniteDimensional K Y]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def matrices (X : Rep.{z} K G) (a : Basis ι K X) (g : G) : Matrix ι ι K :=
  LinearMap.toMatrix a a (X.ρ g)

theorem GradedAction.split_over (P : GradedAction K G A) (H : WeightedCI P.grade)
    (hx : RationalFor P X) (hy : RationalFor P Y) (a : Basis ι K X) (b : Basis κ K Y)
    (pair : StablePair k (matrices X a) (matrices Y b))
    (f : X ⟶ Y) (inj : Function.Injective f.hom) (F : Matrix κ ι k)
    (entries : LinearMap.toMatrix a b f.hom.toLinearMap = F.map (algebraMap k K)) :
    ∃ R : Matrix ι κ k, Retracts (matrices X a) (matrices Y b)
      (F.map (algebraMap k K)) (R.map (algebraMap k K)) := by
  have := P.split_rational H hx hy f inj
  let r := retraction f
  let L := r.hom.toLinearMap
  have inv : L.comp f.hom.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun u : X ⟶ X => u.hom x) (IsSplitMono.id f)
  have he (g : G) : L.comp (Y.ρ g) = (X.ρ g).comp L :=
    LinearMap.ext (Rep.hom_comm_apply r g)
  apply descend _ _ _ pair
  refine ⟨LinearMap.toMatrix b a L,?_,fun g => ?_⟩
  · rw [← entries, ← LinearMap.toMatrix_comp,inv,LinearMap.toMatrix_id]
  · rw [matrices,matrices,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,he]

/-- Over k = ℚ and K its algebraic closure, this gives a rational matrix
commuting with the action on the full group over K. -/
theorem WeightedCI.split_over (H : WeightedCI V)
    {X Y : Rep.{z} K (group V)} [FiniteDimensional K X] [FiniteDimensional K Y]
    (hx : RationalFor (action V) X) (hy : RationalFor (action V) Y)
    (a : Basis ι K X) (b : Basis κ K Y)
    (pair : StablePair k (matrices X a) (matrices Y b))
    (f : X ⟶ Y) (inj : Function.Injective f.hom) (F : Matrix κ ι k)
    (entries : LinearMap.toMatrix a b f.hom.toLinearMap = F.map (algebraMap k K)) :
    ∃ R : Matrix ι κ k, Retracts (matrices X a) (matrices Y b)
      (F.map (algebraMap k K)) (R.map (algebraMap k K)) :=
  (action V).split_over H hx hy a b pair f inj F entries

end Monodromy
