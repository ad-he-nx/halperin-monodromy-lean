module

public import ArbitraryMonodromy.DescendDGAH
public import ArbitraryMonodromy.DescendCup

@[expose] public section

/-! Cup product on the cohomology of a differential graded algebra. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (A : DGA k) {i j n : ℕ}

def cycles (i j n : ℕ) (e : i+j=n) : A.Z i →ₗ[k] A.Z j →ₗ[k] A.Z n :=
  LinearMap.mk₂ k (fun x y => ⟨A.mul i j n e x.val y.val,by
    subst n
    change A.d (i+j) _ = 0
    rw [A.leibniz,A.closed_of_mem,A.closed_of_mem,LinearMap.map_zero₂,map_zero,smul_zero,
      add_zero]⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

lemma cycles_val (e : i+j=n) (x : A.Z i) (y : A.Z j) :
    (A.cycles i j n e x y).val = A.mul i j n e x.val y.val := rfl

lemma exact_left (e : i+j=n) (x : A.Z i) (hx : x ∈ A.boundaries i) (y : A.Z j) :
    A.toH n (A.cycles i j n e x y) = 0 := by
  cases i with
  | zero => rw [show x = 0 from hx,LinearMap.map_zero₂,map_zero]
  | succ i =>
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hx
    obtain rfl : n = i+j+1 := by omega
    apply (A.zero_iff _).mpr
    exact ⟨A.mul _ _ _ rfl a y.val,by
      rw [A.leibniz,A.closed_of_mem,map_zero,smul_zero,add_zero];rfl⟩

lemma exact_right (e : i+j=n) (y : A.Z j) (hy : y ∈ A.boundaries j) (x : A.Z i) :
    A.toH n (A.cycles i j n e x y) = 0 := by
  cases j with
  | zero => rw [show y = 0 from hy,map_zero,map_zero]
  | succ j =>
    obtain ⟨b,rfl⟩ := LinearMap.mem_range.mp hy
    obtain rfl : n = i+j+1 := by omega
    apply (A.zero_iff _).mpr
    exact ⟨((-1:k)^i)⁻¹ • A.mul _ _ _ rfl x.val b,by
      rw [map_smul,A.leibniz,A.closed_of_mem,LinearMap.map_zero₂,zero_add,
        inv_smul_smul₀ (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))]
      rfl⟩

def cup (i j : ℕ) : A.H i →ₗ[k] A.H j →ₗ[k] A.H (i+j) :=
  LocalSystems.CochainData.bilinearQuotient (A.boundaries i) (A.boundaries j)
    ((A.cycles i j _ rfl).compr₂ (A.toH _)) (A.exact_left rfl) (A.exact_right rfl)

lemma cup_toH (x : A.Z i) (y : A.Z j) :
    A.cup i j (A.toH _ x) (A.toH _ y) = A.toH _ (A.cycles i j _ rfl x y) := rfl

lemma Hom.mapH_cup {A B : DGA k} (f : A.Hom B) (x : A.H i) (y : A.H j) :
    f.mapH (i+j) (A.cup i j x y) = B.cup i j (f.mapH i x) (f.mapH j y) := by
  obtain ⟨x,rfl⟩ := A.onto i x
  obtain ⟨y,rfl⟩ := A.onto j y
  rw [cup_toH,f.mapH_toH,f.mapH_toH,f.mapH_toH,cup_toH]
  exact congrArg (B.toH _) (Subtype.ext (f.map_mul _ _ _ rfl x.val y.val))

end Monodromy.PL.DGA
