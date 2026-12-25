module

public import ArbitraryMonodromy.SingularPureBetti

@[expose] public section

/-! A filtered perturbation of a pure cochain complex. In total degree n
the i-th exterior component has internal weight n+i. The leading part
of the differential is Koszul. The remaining terms increase the exterior
degree. There is no boundedness hypothesis on total degree. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

/-- The product is finite in effect, since all components above
the number of equations are zero. -/
abbrev columns (w : ι → ℤ) (F : Seq) (n : ℤ) := (i : ℕ) → part w F i (n+i)

structure Perturbation (w : ι → ℤ) (F : Seq) where
  D (n : ℤ) : columns w F n →ₗ[k] columns w F (n+1)
  square (n : ℤ) (x : columns w F n) : D (n+1) (D n x) = 0
  leading (n : ℤ) (i : ℕ) (x : columns w F n) (hx : ∀ j < i, x j = 0) :
    (D n x i).val = d F (x (i+1)).val

namespace Perturbation
variable (P : Perturbation w F) {m : ℤ}

lemma columns_top (x : columns w F n) (i : ℕ) (hi : F.length < i) : x i = 0 := by
  apply Subtype.ext
  have hx := (x i).property
  exact (outside (.inr (by omega))).le hx

def δ (e : m+1=n) : columns w F m →ₗ[k] columns w F n := e ▸ P.D m

lemma δ_leading (e : m+1=n) (i : ℕ) (x : columns w F m) (hx : ∀ j < i, x j = 0) :
    (P.δ e x i).val = d F (x (i+1)).val := by
  subst n
  exact P.leading m i x hx

lemma δ_zero (e : m+1=n) (x : columns w F m) :
    (P.δ e x 0).val = d F (x 1).val :=
  P.δ_leading e 0 x (by simp)

lemma δ_square (e : m+1=n) (x : columns w F m) : P.D n (P.δ e x) = 0 := by
  subst n
  exact P.square m x

lemma δ_of_zero (e : m+1=n) (i : ℕ) (x : columns w F m) (hx : ∀ j ≤ i, x j = 0) :
    ∀ j < i, P.δ e x j = 0 := by
  intro j hj
  apply Subtype.ext
  rw [P.δ_leading e j x (fun l h => hx l (by omega)),hx (j+1) (by omega),
    Submodule.coe_zero,map_zero]
  rfl

def quotientMap (w : ι → ℤ) (F : Seq) (n : ℤ) :
    columns w F n →ₗ[k] (S ⧸ relations F) where
  toFun x := Ideal.Quotient.mkₐ k (relations F) (readPoly F (x 0).val)
  map_add' x y := by simp
  map_smul' c x := by simp

lemma quotientMap_apply (x : columns w F n) :
    quotientMap w F n x = Ideal.Quotient.mk _ (readPoly F (x 0).val) := rfl

lemma quotient_mem (x : columns w F n) :
    quotientMap w F n x ∈ piece w (relations F) n := by
  have hx : (x 0).val ∈ part w F 0 n := by simpa using (x 0).property
  exact mem_piece.mpr ⟨_,read_mem hx,rfl⟩

lemma quotient_vanish {x : columns w F n} (hx : x 0 = 0) : quotientMap w F n x = 0 := by
  rw [quotientMap_apply,hx,Submodule.coe_zero,map_zero,map_zero]

lemma quotient_exact (hf : Homogeneous w F) (x : columns w F n) :
    quotientMap w F n x = 0 ↔ (x 0).val ∈ boundaries w F 0 n := by
  rw [quotientMap_apply,Ideal.Quotient.eq_zero_iff_mem]
  have hx : (x 0).val ∈ part w F 0 n := by simpa using (x 0).property
  exact boundary_iff hf hx

lemma quotient_boundary (e : m+1=n) (x : columns w F m) :
    quotientMap w F n (P.δ e x) = 0 := by
  rw [quotientMap_apply,P.δ_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact read_boundary _

lemma quotient_surj (t : piece w (relations F) n) :
    ∃ x : columns w F n, quotientMap w F n x = t.val := by
  obtain ⟨u,hu,he⟩ := mem_piece.mp t.property
  have hx : insertPoly F u ∈ part w F (↑(0:ℕ)) (n+↑(0:ℕ)) := by
    simpa using insert_mem F hu
  refine ⟨Pi.single (M := fun j : ℕ => part w F j (n+j)) 0 ⟨_,hx⟩,?_⟩
  rw [quotientMap_apply,Pi.single_eq_same,read_insert]
  exact he

end Perturbation
end Monodromy.Pure
