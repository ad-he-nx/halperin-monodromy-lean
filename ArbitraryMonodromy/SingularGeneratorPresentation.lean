module

public import ArbitraryMonodromy.SingularShift

@[expose] public section

/-! A homogeneous basis of the free generators of the minimal model.
The presentation consists of a spanning property and the universal
property of the underlying graded algebra. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}

structure Presentation (A : DGA k) (t : ι → ℕ) where
  x (a : ι) : A.obj (t a)
  positive (a : ι) : 1 < t a
  span (P : ∀ i, Submodule k (A.obj i))
    (unit : A.unit ∈ P 0) (gen : ∀ a, x a ∈ P (t a))
    (mul : ∀ i j n e y z, y ∈ P i → z ∈ P j → A.mul i j n e y z ∈ P n) :
    ∀ i y, y ∈ P i
  lift (T : DGA k) (g : ∀ a, T.obj (t a)) :
    ∃ f : A.GradedHom T, ∀ a, f.map (t a) (x a) = g a

namespace Presentation
variable (P : A.Presentation t)

theorem induction (R : ∀ i, A.obj i → Prop)
    (unit : R 0 A.unit) (gen : ∀ a, R (t a) (P.x a))
    (zero : ∀ i, R i 0) (add : ∀ i y z, R i y → R i z → R i (y+z))
    (smul : ∀ i (c : k) y, R i y → R i (c • y))
    (mul : ∀ i j n e y z, R i y → R j z → R n (A.mul i j n e y z))
    (i : ℕ) (x : A.obj i) : R i x :=
  P.span (fun j => {
    carrier := {x | R j x}
    add_mem' := fun {x y} => add j x y
    zero_mem' := zero j
    smul_mem' := smul j }) unit gen mul i x

theorem ext {T : DGA k} (f g : A.GradedHom T)
    (h : ∀ a, f.map (t a) (P.x a) = g.map (t a) (P.x a))
    (i : ℕ) (x : A.obj i) : f.map i x = g.map i x := by
  induction i,x using P.induction with
  | unit => rw [f.map_unit,g.map_unit]
  | gen a => exact h _
  | zero i => rw [map_zero,map_zero]
  | add i y z hy hz => rw [map_add,map_add,hy,hz]
  | smul i c y hy => rw [map_smul,map_smul,hy]
  | mul i j n e y z hy hz => rw [f.map_mul,g.map_mul,hy,hz]

end Presentation

namespace Minimal
variable (B : DGA k)

abbrev BasisIndex (n : ℕ) := Module.Free.ChooseBasisIndex k (generators B n).V

abbrev Index := Σ n : ℕ, BasisIndex B n

def degree (a : Index B) : ℕ := a.1 + 2

def basis (n : ℕ) : Module.Basis (BasisIndex B n) k (generators B n).V :=
  Module.Free.chooseBasis _ _

def variableAt (a : Index B) : (limit B).obj (degree B a) :=
  generator B a.1 (basis B a.1 a.2)

lemma spans (P : ∀ i, Submodule k ((limit B).obj i))
    (unit : (limit B).unit ∈ P 0) (gen : ∀ a, variableAt B a ∈ P (degree B a))
    (mul : ∀ i j n e y z, y ∈ P i → z ∈ P j → (limit B).mul i j n e y z ∈ P n)
    (i : ℕ) (y : (limit B).obj i) : y ∈ P i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 =>
      obtain ⟨c,rfl⟩ := (limit_reduced B).degreeZero y
      exact Submodule.smul_mem _ _ unit
    | 1 =>
      rw [(limit_reduced B).degreeOne y]
      exact Submodule.zero_mem _
    | n+2 =>
      obtain ⟨a,v,rfl⟩ := split B y
      have hp : (limit B).decomposable (n+2) ≤ P (n+2) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,j,e,hi,hj,x,z,rfl⟩
        exact mul _ _ _ e x z (ih i (by omega) x) (ih j (by omega) z)
      have hv : ⊤ ≤ (P (n+2)).comap (generator B n) := by
        rw [← (basis B n).span_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨b,rfl⟩
        exact gen ⟨n,b⟩
      exact Submodule.add_mem _ (hp (old_product B a)) (hv (Submodule.mem_top (x := v)))

def presentation (h : B.unit ≠ 0) : (limit B).Presentation (degree B) where
  x := variableAt B
  positive _ := by unfold degree; omega
  span := spans B
  lift T g := by
    let m (n : ℕ) := (basis B n).constr k (M' := T.obj (n+2)) (fun b => g ⟨n,b⟩)
    obtain ⟨f,hf⟩ := free B T h m
    refine ⟨f,?_⟩
    rintro ⟨n,b⟩
    exact (hf n (basis B n b)).trans ((basis B n).constr_basis k _ b)

end Minimal
end Monodromy.PL.DGA
