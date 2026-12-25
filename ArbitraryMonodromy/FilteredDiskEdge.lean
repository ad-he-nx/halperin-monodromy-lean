module

public import ArbitraryMonodromy.FilteredScalarEdge
public import ArbitraryMonodromy.SerreTheorems

@[expose] public section

/-! The invariant cycle theorem for Serre fibrations in the range of
the collapse theorem. The maps are the actual restriction maps on
singular cohomology. -/

noncomputable section
namespace Monodromy.Singular.Fib.DiskLifting
open LocalSystems CategoryTheory Vertical
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {π : ContinuousMap Y X} {A : Type u}
    [CommRing A] [Algebra k A] (h : DiskLifting π) (b : X) (M : Model k (fibre π b) A)

open TensorProduct Pages

abbrev calculation [FiniteDimensional k A] := h.serre.calculation b M

lemma row_zero (even : ∀ i, Odd i → M.grade i = ⊥) (L : System k X) (r : ℤ)
    (hr : Odd r) (x : FundamentalGroupoid X) (a : ((h.system b M).row L r).obj x) :
    a = 0 := by
  change L.obj x ⊗[k] (h.system b M).grade x r at a
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha,hb,zero_add]
  | tmul v w =>
    have bot : (h.system b M).grade x r = ⊥ := by
      rw [system,h.serre.system_grade]; exact even r hr
    have hw : w = 0 := Subtype.ext (show w.val ∈ (⊥ : Submodule k A) from bot ▸ w.property)
    rw [hw,TensorProduct.tmul_zero]

include h in
theorem even_rows [FiniteDimensional k A] (even : ∀ i, Odd i → M.grade i = ⊥) :
    EvenRows (sequence k π).obj := by
  intro L a i out
  by_cases ha : a < 0
  · exact quadrant π L 2 a i (.inl ha)
  rcases out with hi|hi
  · exact quadrant π L 2 a i (.inr hi)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ℤ) = a := ⟨a.toNat,by omega⟩
  let R := (h.serre.firstPage b M).row L i
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ((R.bijective (normalization k X) n).injective ?_)⟩
  obtain ⟨x,hx⟩ := (base k X).onto n ((h.system b M).row L i) (R.descend n x)
  obtain ⟨y,hy⟩ := (base k X).onto n ((h.system b M).row L i) (R.descend n y)
  refine hx.symm.trans (Eq.trans ?_ hy)
  apply congrArg ((base k X).toH n _)
  apply Subtype.ext
  exact funext fun a => (h.row_zero b M even L i hi _ (x.val a)).trans
    (h.row_zero b M even L i hi _ (y.val a)).symm

/-- A fibre value in the tensor row extends to the total space precisely
when all loops fix it. -/
theorem invariant_cycles [FiniteDimensional k A] (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) (field : FieldRange k A)
    (L : System k X) (n : ℕ) (x : ((h.system b M).row L n).obj ⟨b⟩) :
    (∃ w : (D k Y).Group n ((pullback π).obj L),
      trivialH π L n b (preH (inc π b) ((pullback π).obj L) n w) =
        (h.calculation b M).B.rowEquiv (h.serre.condition k) L n ⟨b⟩ x) ↔
      fixed ((h.system b M).row L n) b x :=
  (h.calculation b M).invariant_cycles (h.serre.degenerates b M H even field) L n b x

/-- Scalar form using the geometric cohomology transport. -/
theorem scalar_invariant_cycles (ci : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) (field : FieldRange k A)
    (n : ℕ) (x : Singular.H k (fibre π b) n) :
    x ∈ LinearMap.range (mapH k (inc π b) n) ↔
      ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b,
        (h.serre.condition k).move g n x = x := by
  let _ : FiniteDimensional k A := ci.finite
  exact (h.calculation b M).scalar_invariant_cycles (h.serre.degenerates b M ci even field) n b x

end Monodromy.Singular.Fib.DiskLifting
