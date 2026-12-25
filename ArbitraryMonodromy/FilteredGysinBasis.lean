module

public import ArbitraryMonodromy.DescendSphereModel

@[expose] public section

/-! A nilpotent degree-two class satisfying the Gysin exactness
bounds supplies the truncated polynomial basis. Above the candidate
top degree an injective nilpotent multiplication forces vanishing. -/

noncomputable section
namespace Monodromy.Singular.Fib.Truncated
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]

lemma single_zero {d : ℕ} {a : H k X d} (ha : single d a = 0) : a = 0 :=
  DirectSum.of_injective _ (β := H k X) (ha.trans (map_zero (single (k:=k) (Y:=X) d)).symm)

variable (x : H k X 2) (n : ℕ)
    (hi : ∀ a : ℕ, a ≠ 2*n → Function.Injective (fun y : H k X a => cupH y x))
    (hs : ∀ a : ℕ, a+2 ≠ 2*n+1 → Function.Surjective (fun y : H k X a => cupH y x))

include hi in
lemma nil_above (m a : ℕ) (ha : 2*n < a) (y : H k X a)
    (h : single a y * (single 2 x)^m = 0) : y = 0 := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero,mul_one] at h
    exact single_zero h
  | succ m ih =>
    rw [pow_succ'] at h
    have he := (_root_.mul_assoc (single a y) (single 2 x) ((single 2 x)^m)).trans h
    rw [single_mul] at he
    have H := ih (a+2) (by omega) (cupH y x) he
    exact hi a ha.ne' (H.trans (LinearMap.map_zero₂ cupH x).symm)

include hs in
lemma odd_below (h1 : Subsingleton (H k X 1)) (i : ℕ) (hi : i < n)
    (y : H k X (2*i+1)) : y = 0 := by
  induction i with
  | zero => exact h1.elim _ _
  | succ i ih =>
    revert y
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    intro y
    obtain ⟨z,rfl⟩ := hs (2*i+1) (by omega) y
    rw [ih (by omega) z]
    exact LinearMap.map_zero₂ cupH x

variable [PathConnectedSpace X]

include hi in
lemma gysin_nonzero (i : ℕ) (h : i < n+1) : (single 2 x)^i ≠ 0 := by
  induction i with
  | zero => rw [pow_zero]; exact one_nonzero k X
  | succ i ih =>
    obtain ⟨z,hz⟩ := power_mem x i
    intro he
    rw [pow_succ,← hz,single_mul] at he
    have e : z = 0 := hi (i*2) (by omega)
      ((single_zero he).trans (LinearMap.map_zero₂ cupH x).symm)
    exact ih (by omega) (hz.symm.trans (e ▸ map_zero _))

include hs in
lemma gysin_span (i : ℕ) (y : H k X (i*2)) :
    ∃ c : k, single (i*2) y = c • (single 2 x)^i := by
  induction i with
  | zero =>
    revert y
    rw [zero_mul]
    intro y
    obtain ⟨c,rfl⟩ := degree_zero y
    exact ⟨c,by rw [pow_zero,map_smul]; rfl⟩
  | succ i ih =>
    revert y
    rw [Nat.succ_mul]
    intro y
    obtain ⟨z,rfl⟩ := hs (i*2) (by omega) y
    obtain ⟨c,hc⟩ := ih z
    have H := mul_scaled (A := Total k X) c 1 ((single 2 x)^i) (single 2 x)
    rw [one_smul,mul_one] at H
    exact ⟨c,by rw [← single_mul,hc,pow_succ]; exact H⟩

theorem of_gysin (x : H k X 2) (n : ℕ) (hn : 0 < n)
    (h1 : Subsingleton (H k X 1)) (hz : IsNilpotent (single 2 x))
    (hi : ∀ a : ℕ, a ≠ 2*n → Function.Injective (fun y : H k X a => cupH y x))
    (hs : ∀ a : ℕ, a+2 ≠ 2*n+1 → Function.Surjective (fun y : H k X a => cupH y x)) :
    PowersOf x (n+1) := by
  refine ⟨by omega,by decide,gysin_nonzero x n hi,fun i _ => gysin_span x n hs i,?_⟩
  intro a ha
  suffices ∀ y : H k X a, y = 0 from ⟨fun y z => (this y).trans (this z).symm⟩
  intro y
  by_cases h : 2*n < a
  · obtain ⟨m,hm⟩ := hz
    exact nil_above x n hi m a h y (by rw [hm,mul_zero])
  · have ne := ha (a/2) (by omega)
    have e : a = 2*(a/2)+1 := by omega
    generalize a/2 = b at e
    subst a
    exact odd_below x n hs h1 b (by omega) y

end Monodromy.Singular.Fib.Truncated
