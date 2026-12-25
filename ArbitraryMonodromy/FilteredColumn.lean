module

public import ArbitraryMonodromy.FilteredVertical

@[expose] public section

/-! Interpretation of the first column by restriction to all fibres. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}

abbrev ind (n : ℕ) : Index := (0,n)
abbrev coeff (L : System k X) (x : X) := (pullback (inc π x)).obj ((pullback π).obj L)
abbrev Fibres (L : System k X) (n : ℕ) :=
  ∀ x : X, (D k (fiber π x)).Group n (coeff π L x)

abbrev restricted (L : System k X) (n : ℕ) (x : X) :=
  pre (inc π x) ((pullback π).obj L) n

lemma restrict_d (x : X) (z : Cochains ((pullback π).obj L) n) :
    restricted π L (n+1) x ((totalCochains k π).d n L z) =
    (D k (fiber π x)).d n (coeff π L x) (restricted π L n x z) :=
  pre_d (inc π x) (L := (pullback π).obj L) z

lemma one_mem {z : (totalCochains k π).Total L}
    (h : z ∈ (complex k π L).F 0 (n : ℤ)) :
    z ∈ (complex k π L).F 1 (n : ℤ) ↔ ∀ x, restricted π L n x (z n) = 0 := by
  constructor
  · intro hm
    exact (one_iff π (z n)).mp (((mem_F π).mp hm n).1)
  · intro hm
    apply (mem_F π).mpr
    intro i
    refine ⟨?_,((mem_F π).mp h i).2⟩
    by_cases hi : i = n
    · subst i
      exact (one_iff π (z n)).mpr hm
    · rw [((mem_F π).mp h i).2 (by omega)]
      exact Submodule.zero_mem _

lemma homogeneous (z : Cochains ((pullback π).obj L) n) :
    (totalCochains k π).pack L n z ∈ (complex k π L).F 0 n :=
  (filtrationData k π).pack_mem (L := L) (p := 0) (n := n) (i := n) rfl (by
    change z ∈ filtration π 0 n ((pullback π).obj L)
    rw [filt_full π le_rfl]
    trivial)

lemma differential_one {z : (totalCochains k π).Total L}
    (h : z ∈ (complex k π L).F 0 (n : ℤ)) :
    (complex k π L).d z ∈ (complex k π L).F 1 ((n : ℤ)+1) ↔
      ∀ x, (D k (fiber π x)).d n (coeff π L x) (restricted π L n x (z n)) = 0 := by
  have hd : (complex k π L).d z ∈ (complex k π L).F 0 (↑(n+1) : ℤ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (complex k π L).differential h
  rw [← Nat.cast_one,← Nat.cast_add]
  exact (one_mem π (n := n+1) hd).trans
    (forall_congr' fun x => (congrArg (· = 0) (restrict_d π x (L := L) (z n))).to_iff)

lemma valid (hr : 1 ≤ r) (z : (complex k π L).Z r (ind n)) (x : X) :
    restricted π L n x (z.val n) ∈ (D k (fiber π x)).cycles n (coeff π L x) := by
  obtain ⟨hz,hd⟩ := memZ.mp z.property
  have hm := shift_mem (q := (0 : ℤ)) (m := (n : ℤ)) hz le_rfl (zero_add _)
  exact (differential_one π (L := L) (n := n) hm).mp
    (shift_mem hd (by simp; exact hr) (by simp [total])) x

def onCycles (hr : 1 ≤ r) (L : System k X) (n : ℕ) (x : X) :
    (complex k π L).Z r (ind n) →ₗ[k] (D k (fiber π x)).cycles n (coeff π L x) where
  toFun z := ⟨_,valid π hr z x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atFibres (hr : 1 ≤ r) (L : System k X) (n : ℕ) :
    (complex k π L).Z r (ind n) →ₗ[k] Fibres π L n :=
  LinearMap.pi fun x => ((D k (fiber π x)).toH n _).comp (onCycles π hr L n x)

lemma atFibres_apply (hr : 1 ≤ r) (z : (complex k π L).Z r (ind n)) (x : X) :
    atFibres π hr L n z x =
    (D k (fiber π x)).toH n (coeff π L x) (onCycles π hr L n x z) := rfl

theorem atFibres_surj (L : System k X) (n : ℕ) :
    Function.Surjective (atFibres π le_rfl L n) := by
  intro w
  choose z hz using fun x => (D k (fiber π x)).onto n (coeff π L x) (w x)
  obtain ⟨c,hc⟩ := onto π (M := (pullback π).obj L) (n := n) (fun x => (z x).val)
  let a := (totalCochains k π).pack L n c
  have ha := homogeneous π (L := L) c
  have he (x) : restricted π L n x (a n) = (z x).val := by
    rw [show a n = c from (totalCochains k π).pack_same n c]
    exact hc x
  have cycle : (complex k π L).d a ∈ (complex k π L).F 1 ((n : ℤ)+1) := by
    apply (differential_one π ha).mpr
    intro x
    rw [he]
    exact (z x).property
  have va : a ∈ (complex k π L).Z 1 (ind n) := memZ.mpr
    ⟨shift_mem ha le_rfl (by simp [total]),shift_mem cycle (by simp) (by simp [total])⟩
  refine ⟨⟨a,va⟩,funext fun x => ?_⟩
  exact (congrArg ((D k (fiber π x)).toH n (coeff π L x))
    (show onCycles π le_rfl L n x ⟨a,va⟩ = z x from Subtype.ext (he x))).trans (hz x)

end Monodromy.Singular.Vertical
