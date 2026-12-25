module

public import ArbitraryMonodromy.DescendLebesgue
public import ArbitraryMonodromy.DescendSubdivisionSingular

@[expose] public section

/-! Iterated subdivision of a cochain vanishing on small simplices is eventually
zero on all affine subsimplices of each fixed simplex. The iteration count may
depend on that simplex. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {n m : ℕ} {U V : Set X}
open Filter

def iterate (x : Simplex X n → k) : ℕ → (Simplex X n → k)
  | 0 => x
  | i+1 => refineC (iterate x i)

lemma iterate_closed {x : Simplex X n → k} (hx : d x = 0) (i : ℕ) :
    d (iterate x i) = 0 := by
  induction i with
  | zero => exact hx
  | succ i ih => exact refine_closed _ ih

lemma iterate_vanish (x : Simplex X n → k) (σ : Simplex X m)
    (i : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hx : ∀ v : Vert (Delta m) n, Thin v ((ratio n)^i * r) → realize x σ v = 0)
    (v : Vert (Delta m) n) (hv : Thin v r) :
    realize (iterate x i) σ v = 0 := by
  induction i generalizing r v with
  | zero =>
    rw [pow_zero,one_mul] at hx
    exact hx v hv
  | succ i ih =>
    rw [iterate,realize_refine]
    apply sub_vanish hr _ _ v hv
    exact ih _ (mul_nonneg (ratio_nonneg _) hr) (by rwa [← mul_assoc,← pow_succ])

lemma realize_small (x : Simplex X n → k) (hx : ∀ τ, Small U V τ → x τ = 0)
    (σ : Simplex X m) (hσ : Small U V σ) (i : ℕ) : realize (iterate x i) σ = 0 := by
  induction i with
  | zero => exact funext fun _ => hx _ (hσ.comp _)
  | succ i ih =>
    rw [iterate,realize_refine,ih,map_zero]

theorem eventually_zero (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = Set.univ)
    (x : Simplex X n → k) (hx : ∀ τ, Small U V τ → x τ = 0)
    (σ : Simplex X m) : ∀ᶠ i in atTop, realize (iterate x i) σ = 0 := by
  obtain ⟨r,hr,hsmall⟩ := lebesgue hu hv cover σ
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hr (ratio_lt n)
  filter_upwards [eventually_ge_atTop N] with i hi'
  have hi := lt_of_le_of_lt (pow_le_pow_of_le_one (ratio_nonneg n) (ratio_lt n).le hi') hN
  funext v
  apply iterate_vanish x σ i 1 zero_le_one _ v (any_thin v)
  intro w hw
  rw [mul_one] at hw
  exact hx _ (hsmall w (fun a b j => (hw a b j).trans hi.le))

def cumulative (x : Simplex X (n+1) → k) : ℕ → (Simplex X n → k)
  | 0 => 0
  | i+1 => cumulative x i + homC (iterate x i)

theorem telescoping (x : Simplex X (n+1) → k) (hx : d x = 0) (i : ℕ) :
    d (cumulative x i) = x - iterate x i := by
  induction i with
  | zero =>
    rw [cumulative,iterate,sub_self]
    exact map_zero _
  | succ i ih =>
    rw [cumulative,show ∀ f g : Simplex X n → k, d (f+g) = d f + d g from
      fun _ _ => map_add _ _ _,ih,hom_closed _ (iterate_closed hx i),iterate]
    abel

theorem cumulative_small (x : Simplex X (n+1) → k) (hx : ∀ τ, Small U V τ → x τ = 0)
    (σ : Simplex X n) (hσ : Small U V σ) (i : ℕ) : cumulative x i σ = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cumulative,Pi.add_apply,ih,zero_add,homC,realize_small x hx σ hσ,map_zero]
    rfl

theorem cumulative_stable (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = Set.univ)
    (x : Simplex X (n+1) → k) (hx : ∀ τ, Small U V τ → x τ = 0)
    (σ : Simplex X n) : ∃ c : k, ∀ᶠ i in atTop, cumulative x i σ = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_zero hu hv cover x hx σ)
  refine ⟨cumulative x N σ,eventually_atTop.2 ⟨N,?_⟩⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [cumulative,Pi.add_apply,ih,homC,hN i hi,map_zero,Pi.zero_apply,add_zero]

end Monodromy.Singular.Subdivision
