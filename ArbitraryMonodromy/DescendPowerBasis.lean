module

public import ArbitraryMonodromy.DescendTruncated
public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! A single class with the expected powers gives the truncated
polynomial model, including its grading. -/

noncomputable section
namespace Monodromy.Singular.Fib.Truncated
open Module
universe u v
variable {k : Type u} [Field k] {Y : Type v} [TopologicalSpace Y] {p d i m : ℕ}

lemma power_mem (a : H k Y d) (i : ℕ) :
    ∃ z : H k Y (i*d), single (i*d) z = (single d a)^i := by
  induction i with
  | zero =>
    rw [zero_mul,pow_zero]
    exact ⟨oneH k Y,rfl⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    rw [Nat.succ_mul,pow_succ,← hz,single_mul]
    exact ⟨_,rfl⟩

structure PowersOf (a : H k Y d) (p : ℕ) : Prop where
  size : 1 < p
  degree : 0 < d
  nonzero : ∀ i, i < p → (single d a)^i ≠ 0
  span : ∀ i, i < p → ∀ z : H k Y (i*d), ∃ c : k, single (i*d) z = c • (single d a)^i
  outside : ∀ n : ℕ, (∀ i, i < p → i*d ≠ n) → Subsingleton (H k Y n)

lemma mul_scaled {A : Type*} [Ring A] [_root_.Algebra k A] (c t : k) (x y : A) :
    (c • x) * (t • y) = (c*t) • (x*y) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

namespace PowersOf
variable {a : H k Y d} (P : PowersOf a p)
include P

lemma basis (hi : i < p) :
    ∃ e : k ≃ₗ[k] H k Y (i*d), ∀ c, single (i*d) (e c) = c • (single d a)^i := by
  obtain ⟨x,hx⟩ := power_mem a i
  have hn : x ≠ 0 := by
    intro h
    exact P.nonzero i hi (hx.symm.trans (h ▸ map_zero _))
  let f := (LinearMap.id : k →ₗ[k] k).smulRight x
  have inj : Function.Injective f :=
    (injective_iff_map_eq_zero _).mpr fun c hc => (smul_eq_zero.mp hc).resolve_right hn
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨c,hc⟩ := P.span i hi z
    refine ⟨c,DirectSum.of_injective (i*d) (β := H k Y) ?_⟩
    change single (i*d) (c • x) = _
    rw [map_smul,hx]
    exact hc.symm
  refine ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun c => ?_⟩
  change single (i*d) (c • x) = _
  rw [map_smul,hx]

variable (ι : Type u) [Unique ι]

lemma choice (m : ℕ) :
    ∃ e : H k Y m ≃ₗ[k] component ι k p d m,
    ∀ i, i*d = m → ∀ (z : H k Y m) (c : k),
      single m z = c • (single d a)^i → (e z).val = c • (gen ι k p)^i := by
  by_cases hm : ∃ i, i < p ∧ i*d = m
  · obtain ⟨i,hi,rfl⟩ := hm
    obtain ⟨e,he⟩ := P.basis hi
    refine ⟨e.symm.trans (oneDim ι k hi P.degree),?_⟩
    intro j hj z c hz
    obtain rfl := Nat.eq_of_mul_eq_mul_right P.degree hj
    have hc : z = e c := DirectSum.of_injective _ (β := H k Y) (hz.trans (he c).symm)
    rw [hc,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,oneDim_val]
  · push Not at hm
    have hx := P.outside m hm
    have hy : Subsingleton (component ι k p d m) := by
      rw [vanish ι k hm]
      infer_instance
    let e : H k Y m ≃ₗ[k] component ι k p d m :=
      LinearEquiv.ofBijective 0 ⟨fun x y _ => hx.elim x y,fun x => ⟨0,hy.elim _ x⟩⟩
    refine ⟨e,?_⟩
    intro i hi z c hz
    have hp : p ≤ i := le_of_not_gt fun h => hm i h hi
    rw [pow_eq_zero_of_le hp (pow_top ι k p),smul_zero]
    exact congrArg Subtype.val (hy.elim (e z) 0)

noncomputable def degreeIso (P : PowersOf a p) (m : ℕ) :
    H k Y m ≃ₗ[k] component ι k p d m := (P.choice ι m).choose

lemma of_power (i : ℕ) (h : i*d = m) (z : H k Y m) (c : k)
    (hz : single m z = c • (single d a)^i) :
    (P.degreeIso ι m z).val = c • (gen ι k p)^i :=
  (P.choice ι m).choose_spec i h z c hz

lemma written (z : H k Y m) (hz : z ≠ 0) :
    ∃ i, i*d = m ∧ ∃ c : k, single m z = c • (single d a)^i := by
  by_cases h : ∃ i, i < p ∧ i*d = m
  · obtain ⟨i,hi,rfl⟩ := h
    exact ⟨i,rfl,P.span i hi z⟩
  push Not at h
  exact False.elim (hz ((P.outside _ h).elim _ _))

lemma mul {i j : ℕ} (x : H k Y i) (y : H k Y j) :
    (P.degreeIso ι (i+j) (cupH x y)).val =
      (P.degreeIso ι i x).val * (P.degreeIso ι j y).val := by
  by_cases hx : x = 0
  · rw [hx,LinearMap.map_zero₂,map_zero,map_zero,Submodule.coe_zero,Submodule.coe_zero,zero_mul]
  by_cases hy : y = 0
  · rw [hy,map_zero,map_zero,map_zero,Submodule.coe_zero,Submodule.coe_zero,mul_zero]
  obtain ⟨r,hr,c,hc⟩ := P.written x hx
  obtain ⟨s,hs,t,ht⟩ := P.written y hy
  rw [P.of_power ι r hr x c hc,P.of_power ι s hs y t ht,smul_mul_assoc,mul_smul_comm,
    smul_smul,← pow_add]
  apply P.of_power ι (r+s) (by rw [add_mul,hr,hs])
  rw [← single_mul,hc,ht,pow_add]
  exact mul_scaled (A := Total k Y) c t _ _

variable [Fintype ι]

def model (P : PowersOf a p) : Model k Y (Algebra ι k p) :=
  Pure.byCohomology (positive ι P.degree) (graded ι k P.size P.degree)
    (P.degreeIso ι) (P.mul ι)

lemma model_grade : (P.model ι).grade = piece (weight ι d) (ideal ι k p) :=
  Pure.byCohomology_grade (positive ι P.degree) (graded ι k P.size P.degree)
    (P.degreeIso ι) (P.mul ι)

lemma model_gen : (P.model ι).embed d a = gen ι k p := by
  have he := P.of_power ι 1 (one_mul d) a 1 (by rw [one_smul,pow_one])
  rw [one_smul,pow_one] at he
  exact (Pure.byDegree_single (positive ι P.degree) (graded ι k P.size P.degree)
    (P.degreeIso ι) d a).trans he

end PowersOf
end Monodromy.Singular.Fib.Truncated
