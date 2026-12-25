module

public import ArbitraryMonodromy.ExtendedBasis
public import ArbitraryMonodromy.Torus

@[expose] public section

/-! Scalar extension for weighted complete intersections. Corollary 3
can now start with the algebra over the ground field in both clauses. -/

noncomputable section
namespace Monodromy
open Module Transfer Hilbert MvPolynomial Descent TensorProduct
universe u v z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} (K : Type u) [Field K] [Algebra k K]

theorem WeightedCI.baseChange (H : WeightedCI V) : WeightedCI (Extension.grading K V) := by
  obtain ⟨ι,_,w,I,F,P,len,⟨e⟩⟩ := H.minimize
  have eq := P.ideal
  subst I
  have := H.finite
  have := Module.Finite.equiv e.alg.toLinearEquiv
  obtain ⟨β,_,b,δ,hb,sp,li,j,_⟩ := basis_through P.span (isWeightedHomogeneous_one k w)
    (fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨D,hd,ad⟩ := adapted_basis P.graded hb sp li
  obtain ⟨reg,C,hc,ac⟩ := Extension.basis K P hb sp li j
  let L := e.alg.symm.toLinearEquiv
  let B := D.map L
  have src : Adapted B δ V := by
    intro d
    have eq : V d = (piece w (Ideal.ofList F) d).map L.toLinearMap := by
      ext x
      constructor
      · exact fun hx => ⟨e.alg x,(e.mem d x).mpr hx,e.alg.symm_apply_apply _⟩
      · rintro ⟨y,hy,rfl⟩
        exact (e.symm.mem _ _).mpr hy
    rw [eq,ad d,Submodule.map_span,← Set.range_comp]
    rfl
  let f := (Extension.inc K F).comp e.alg.toRingEquiv.toRingHom
  have scalar (c : k) (x : A) : f (c • x) = algebraMap k K c • f x := by
    change Extension.inc K F (e.alg (c • x)) = _
    rw [map_smul,Extension.inc_scalar]
    rfl
  have basis (i) : f (B i) = C i := by
    change Extension.inc K F (e.alg (e.alg.symm (D i))) = C i
    rw [AlgEquiv.apply_symm_apply,hd,hc]
    rfl
  refine ⟨Module.Finite.of_basis (B.baseChange K),ι,inferInstance,w,Extension.equations K F,
    P.positive,?_,reg,by simp [Extension.equations,len],Extension.graded f scalar basis src ac⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,Extension.homogeneous K (P.sorted.homogeneous x hx)⟩

/-- Torus theorem for the geometric automorphism group of the given
algebra, for example after extending scalars from ℚ to ℂ. -/
theorem WeightedCI.geometric_torus [CharZero K] [IsAlgClosed K] (H : WeightedCI V) :
    Nonempty (Torus.SplitComponent (Extension.grading K V)) :=
  (H.baseChange K).identity_torus

variable {K} [IsGalois k K] [CharZero K]
    {β ι κ : Type*} [Fintype β] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Basis β k A} {δ : β → ℤ}

/-- Over k = ℚ one may take K to be an algebraic closure. In homogeneous
coordinates on A, consider representations of the geometric group whose
entries are regular functions over k, with a k-defined inclusion F.
The resulting k-matrix R is equivariant over the full extension. -/
theorem WeightedCI.geometric_splitting (H : WeightedCI V) (ad : Adapted B δ V)
    {X Y : Rep.{z} K (group (Extension.grading K V))}
    (a : Basis ι K X) (b : Basis κ K Y)
    (hx : DefinedOver k (B.baseChange K) (X := X) a)
    (hy : DefinedOver k (B.baseChange K) (X := Y) b)
    (f : X ⟶ Y) (inj : Function.Injective f.hom) (F : Matrix κ ι k)
    (entries : LinearMap.toMatrix a b f.hom.toLinearMap = F.map (algebraMap k K)) :
    ∃ R : Matrix ι κ k, Retracts (matrices X a) (matrices Y b)
      (F.map (algebraMap k K)) (R.map (algebraMap k K)) :=
  (H.baseChange K).rational_form (Extension.adapted K ad) (Extension.table K B)
    a b hx hy f inj F entries

end Monodromy
