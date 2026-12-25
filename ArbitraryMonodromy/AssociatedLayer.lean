module

public import ArbitraryMonodromy.SerreSequence

@[expose] public section

/-! E₀ computed directly on the singular simplices of exact projected
dimension p. Extension by zero proves surjectivity even when the
coefficient groups or the set of simplices are infinite. -/

noncomputable section
namespace Monodromy.Filtered
variable {k : Type*} [Field k] (A : Filtered k) (i : Index)

lemma Z_zero : A.Z 0 i = A.F i.1 (total i) := by
  apply inf_eq_left.mpr
  rw [add_zero]
  exact fun _ hx => A.differential hx

lemma B_zero : A.B 0 i = A.F (i.1+1) (total i) := by
  apply sup_eq_left.mpr
  rw [sub_zero]
  rintro _ ⟨x,hx,rfl⟩
  simpa only [sub_add_cancel] using A.differential hx

end Monodromy.Filtered

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y]
open Filtered
variable (π : ContinuousMap Y X) (L : System k X) (p n : ℕ)

def ExactDim {n : ℕ} (σ : Simplex X n) (p : ℕ) :=
  Factors σ p ∧ ∀ m < p, ¬Factors σ m

abbrev Layer := {σ : Simplex Y n // ExactDim (π.comp σ) p}

abbrev Values := (σ : Layer π p n) → L.obj ⟨π (σ.val (first n))⟩

abbrev slot (p n : ℕ) : Index := ((p : ℤ), (n : ℤ)-p)

lemma slot_total : total (slot p n) = n := by simp [total]

def readLayer : (complex k π L).Z 0 (slot p n) →ₗ[k] Values π L p n where
  toFun x σ := (show Cochains ((pullback π).obj L) n from x.val n) σ.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma layer_ker (x : (complex k π L).Z 0 (slot p n)) :
    readLayer π L p n x = 0 ↔ x.val ∈ (complex k π L).B 0 (slot p n) := by
  have hx := (memZ.mp x.property).1
  rw [slot_total] at hx
  have hx := (mem_F π (L := L) (x := x.val)).mp hx
  rw [B_zero,slot_total]
  erw [mem_F π (L := L) (x := x.val)]
  constructor
  · intro h i
    refine ⟨?_,(hx i).2⟩
    by_cases ie : i = n
    · subst i
      intro σ m lt hf
      change (m : ℤ) < (p : ℤ)+1 at lt
      by_cases small : ∃ r < p, Factors (π.comp σ) r
      · obtain ⟨r,hr,hf⟩ := small
        exact (hx n).1 σ r (by change (r : ℤ) < (p : ℤ); omega) hf
      · have hm : m = p := by
          by_contra hn
          exact small ⟨m,by omega,hf⟩
        subst m
        exact congrFun h ⟨σ,hf,fun r hr h' => small ⟨r,hr,h'⟩⟩
    · rw [(hx i).2 (by omega)]
      exact Submodule.zero_mem _
  · intro h
    funext σ
    exact (h n).1 σ.val p (by simp) σ.property.1

def extendZero (x : Values π L p n) : Cochains ((pullback π).obj L) n := by
  classical
  exact fun σ => if h : ExactDim (π.comp σ) p then x ⟨σ,h⟩ else 0

lemma extendZero_mem (x : Values π L p n) :
    extendZero π L p n x ∈ filtration π p n ((pullback π).obj L) := by
  classical
  intro σ m lt h
  exact dite_eq_right (fun H : ExactDim (π.comp σ) p => H.2 m (by omega) h)

lemma layer_surj : Function.Surjective (readLayer π L p n) := by
  classical
  intro x
  let z : (totalCochains k π).Total L := Pi.single n (extendZero π L p n x)
  have hz : z ∈ (complex k π L).Z 0 (slot p n) := by
    rw [Z_zero,slot_total,mem_F]
    intro i
    by_cases h : i = n
    · subst i
      rw [show z n = extendZero π L p n x from Pi.single_eq_same _ _]
      exact ⟨extendZero_mem π L p n x,by simp⟩
    · rw [show z i = 0 from Pi.single_eq_of_ne h _]
      exact ⟨Submodule.zero_mem _,fun _ => rfl⟩
  refine ⟨⟨z,hz⟩,?_⟩
  funext σ
  have he : z n = extendZero π L p n x := Pi.single_eq_same _ _
  exact (congrFun he σ.val).trans (dite_eq_left σ.property)

/-- The full degree-n associated graded space at filtration p. -/
def layerEquiv : (complex k π L).E 0 (slot p n) ≃ₗ[k] Values π L p n := by
  let A := complex k π L
  let f := (A.N 0 (slot p n)).liftQ (readLayer π L p n)
    (fun x hx => (layer_ker π L p n x).mpr hx)
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨z,rfl⟩ := Filtered.repr x
    exact (cl_zero z).mpr ((layer_ker π L p n z).mp h)
  · intro y
    obtain ⟨x,hx⟩ := layer_surj π L p n y
    exact ⟨A.cl 0 _ x,hx⟩

end Monodromy.Singular
