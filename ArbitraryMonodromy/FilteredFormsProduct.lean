module

public import ArbitraryMonodromy.FilteredForms

@[expose] public section

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Type} [TopologicalSpace X]

namespace Product
variable (P : Product A) (X : Type) [TopologicalSpace X]

lemma exact_left (e : i+j=n) (x : A.Z X i) (hx : x ∈ A.boundaries X i) (y : A.Z X j) :
    A.toH X n (P.cycles X i j n e x y) = 0 := by
  cases i with
  | zero =>
    rw [show x = 0 from hx,LinearMap.map_zero₂,map_zero]
  | succ i =>
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hx
    obtain rfl : n = i+j+1 := by omega
    apply (A.zero_iff X _).mpr
    refine ⟨P.times X i j (i+j) rfl (A.raw X a) (A.raw X y.val),?_⟩
    rw [P.leibniz_forms X,show A.D X j (A.raw X y.val) = 0 from y.property,map_zero,smul_zero,add_zero]
    rfl

lemma exact_right (e : i+j=n) (y : A.Z X j) (hy : y ∈ A.boundaries X j) (x : A.Z X i) :
    A.toH X n (P.cycles X i j n e x y) = 0 := by
  cases j with
  | zero => rw [show y = 0 from hy,map_zero,map_zero]
  | succ j =>
    obtain ⟨b,rfl⟩ := LinearMap.mem_range.mp hy
    obtain rfl : n = i+j+1 := by omega
    apply (A.zero_iff X _).mpr
    refine ⟨((-1:k)^i)⁻¹ • P.times X i j (i+j) rfl (A.raw X x.val) (A.raw X b),?_⟩
    rw [map_smul,P.leibniz_forms X,show A.D X i (A.raw X x.val) = 0 from x.property,
      LinearMap.map_zero₂,zero_add,inv_smul_smul₀ (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))]
    rfl

def cup (i j : ℕ) : A.H X i →ₗ[k] A.H X j →ₗ[k] A.H X (i+j) :=
  CochainData.bilinearQuotient (A.boundaries X i) (A.boundaries X j) ((P.cycles X i j _ rfl).compr₂ (A.toH X _))
    (P.exact_left X rfl) (P.exact_right X rfl)

lemma cup_toH (x : A.Z X i) (y : A.Z X j) :
    P.cup X i j (A.toH X i x) (A.toH X j y) =
      A.toH X (i+j) (P.cycles X i j _ rfl x y) := rfl

end Product
end Diagram
end Monodromy.PL
