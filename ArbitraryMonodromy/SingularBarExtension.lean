module

public import ArbitraryMonodromy.SingularGraded

@[expose] public section

/-! Algebraic data for the based-path comparison. The total algebra
is acyclic in positive degrees and free as a graded module over the
base. Its restriction to the fibre has zero differential and is a
free graded-commutative algebra on the desuspended indecomposables. -/

noncomputable section
namespace Monodromy.PL.Bar

variable {M F : DGA ℚ} {n i j l : ℕ}

/-- A graded-commutative algebra generated freely in strictly positive
degrees. The vector space indexed by i occurs in degree i+1. -/
structure Free (V : ℕ → ModuleCat.{0} ℚ) (F : DGA ℚ) where
  generator (i : ℕ) : V i →ₗ[ℚ] F.obj (i+1)
  span (P : ∀ i, Submodule ℚ (F.obj i))
    (unit : F.unit ∈ P 0) (gen : ∀ i v, generator i v ∈ P (i+1))
    (mul : ∀ i j n e y z, y ∈ P i → z ∈ P j → F.mul i j n e y z ∈ P n) :
    ∀ i y, y ∈ P i
  lift (T : DGA ℚ) (g : ∀ i, V i →ₗ[ℚ] T.obj (i+1)) :
    ∃ f : F.GradedHom T, ∀ i v, f.map (i+1) (generator i v) = g i v

abbrev desuspend (M : DGA ℚ) (i : ℕ) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (M.Q (i+2))

/-- The extension is equipped with a universal lifting property to
acyclic algebras, in particular the forms on the based path space. -/
structure Extension (M : DGA ℚ) where
  P : DGA ℚ
  F : DGA ℚ
  ι : M.Hom P
  ρ : P.Hom F
  lift : F.GradedHom P
  zero_d (i : ℕ) (x : F.obj i) : F.d i x = 0
  section_eq (j : ℕ) (y : F.obj j) : ρ.map j (lift.map j y) = y
  constants (x : F.obj 0) : ∃ c : ℚ, x = c • F.unit
  unit_ne : F.unit ≠ 0
  kills (i : ℕ) (hi : 0 < i) (x : M.obj i) : ρ.map i (ι.map i x) = 0
  exact (i : ℕ) (x : P.obj (i+1)) (h : P.d _ x = 0) : ∃ y, P.d i y = x
  degreeZero (x : P.obj 0) : ∃ c : ℚ, x = c • P.unit
  extends_to (A : DGA ℚ) (ha : ∀ i, Subsingleton (A.H (i+1))) (f : M.Hom A) :
    ∃ g : P.Hom A, ∀ i x, g.map i (ι.map i x) = f.map i x
  span (n : ℕ) (U : Submodule ℚ (P.obj n))
    (h : ∀ i j e x y, P.mul i j n e (ι.map i x) (lift.map j y) ∈ U) :
    ∀ z, z ∈ U
  linear (n : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : ∀ i j, i+j=n → M.obj i →ₗ[ℚ] F.obj j →ₗ[ℚ] V) :
    ∃ T : P.obj n →ₗ[ℚ] V, ∀ i j e x y,
      T (P.mul i j n e (ι.map i x) (lift.map j y)) = f i j e x y
  free : Free (desuspend M) F

namespace Extension

variable (E : Extension M)

def μ (i j n : ℕ) (e : i+j=n) : M.obj i →ₗ[ℚ] E.F.obj j →ₗ[ℚ] E.P.obj n :=
  LinearMap.mk₂ ℚ (fun x y => E.P.mul i j n e (E.ι.map i x) (E.lift.map j y))
    (fun _ _ _ => by rw [map_add,LinearMap.map_add₂])
    (fun _ _ _ => by rw [map_smul,LinearMap.map_smul₂])
    (fun _ _ _ => by rw [map_add,map_add])
    (fun _ _ _ => by rw [map_smul,map_smul])

lemma μ_apply (e : i+j=n) (x : M.obj i) (y : E.F.obj j) :
    E.μ i j n e x y = E.P.mul i j n e (E.ι.map i x) (E.lift.map j y) := rfl

lemma μ_unit (y : E.F.obj n) : E.μ 0 n n (Nat.zero_add _) M.unit y = E.lift.map n y := by
  rw [μ_apply,E.ι.map_unit,E.P.one_mul]

lemma unit_μ (x : M.obj n) : E.μ n 0 n rfl x E.F.unit = E.ι.map n x := by
  rw [μ_apply,E.lift.map_unit,E.P.mul_one]

lemma ρ_μ (e : i+j=n) (hi : 0 < i) (x : M.obj i) (y : E.F.obj j) :
    E.ρ.map n (E.μ i j n e x y) = 0 := by
  rw [μ_apply,E.ρ.map_mul,E.kills i hi,LinearMap.map_zero₂]

theorem ext {V : Type} [AddCommGroup V] [Module ℚ V]
    {T U : E.P.obj n →ₗ[ℚ] V}
    (h : ∀ i j e x y, T (E.μ i j n e x y) = U (E.μ i j n e x y)) :
    T = U := by
  apply LinearMap.ext
  intro z
  exact E.span n (LinearMap.eqLocus T U) h z

theorem induction (R : E.P.obj n → Prop)
    (zero : R 0)
    (add : ∀ x y, R x → R y → R (x+y))
    (smul : ∀ (c : ℚ) x, R x → R (c • x))
    (prod : ∀ i j e x y, R (E.μ i j n e x y)) (z : E.P.obj n) : R z :=
  E.span n { carrier := {x | R x}
             zero_mem' := zero
             add_mem' := fun {x y} => add x y
             smul_mem' := smul } prod z

def positive (n : ℕ) : Submodule ℚ (E.P.obj n) :=
  Submodule.span ℚ {z | ∃ i j e, 2 ≤ i ∧ ∃ x y, E.μ i j n e x y = z}

lemma mem_positive (e : i+j=n) (hi : 2 ≤ i) (x : M.obj i) (y : E.F.obj j) :
    E.μ i j n e x y ∈ E.positive n :=
  Submodule.subset_span ⟨i,j,e,hi,x,y,rfl⟩

lemma kernel (hr : M.Reduced) (z : E.P.obj n) (hz : E.ρ.map n z = 0) :
    z ∈ E.positive n := by
  let L := LinearMap.id - (E.lift.map n).comp (E.ρ.map n)
  have he : z ∈ (E.positive n).comap L := by
    apply E.span
    intro i j e x y
    change E.μ i j n e x y - E.lift.map n (E.ρ.map n (E.μ i j n e x y)) ∈ E.positive n
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · obtain rfl : n = j := by omega
      obtain ⟨c,rfl⟩ := hr.degreeZero x
      rw [LinearMap.map_smul₂,μ_unit,map_smul,E.section_eq,map_smul,sub_self]
      exact Submodule.zero_mem _
    rw [ρ_μ _ _ hi,map_zero,sub_zero]
    by_cases h : i = 1
    · subst i
      rw [hr.degreeOne x,LinearMap.map_zero₂]
      exact Submodule.zero_mem _
    exact E.mem_positive _ (by omega) x y
  change z - E.lift.map n (E.ρ.map n z) ∈ E.positive n at he
  rwa [hz,map_zero,sub_zero] at he

theorem triangular (hr : M.Reduced) (y : E.F.obj n) :
    E.P.d n (E.lift.map n y) ∈ E.positive (n+1) :=
  E.kernel hr _ (by rw [E.ρ.map_d,E.zero_d])

end Extension
end Monodromy.PL.Bar
