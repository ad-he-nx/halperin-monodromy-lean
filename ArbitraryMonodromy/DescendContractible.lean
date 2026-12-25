module

public import ArbitraryMonodromy.DescendModelEquiv
public import ArbitraryMonodromy.FilteredNormalize

@[expose] public section

/-! The cohomology algebra of a contractible fibre. The constant map
kills normalized positive-degree cochains and projects degree zero
to the span of the unit. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {Y : Type v} [TopologicalSpace Y]

namespace Contractible

lemma one_injective (b : Y) : Function.Injective (fun c : k => c • oneH k Y) := by
  intro c d h
  change c • (D k Y).toH 0 _ ((D k Y).sectionCycle (scalarUnit k Y)) =
    d • (D k Y).toH 0 _ ((D k Y).sectionCycle (scalarUnit k Y)) at h
  rw [← map_smul,← map_smul] at h
  have he := (D k Y).zero_injective _ h
  have hv : c * 1 = d * 1 :=
    congrArg (fun z : (D k Y).cycles 0 (constant Y (ModuleCat.of k k)) =>
      z.val (ContinuousMap.const _ b)) he
  rwa [mul_one,mul_one] at hv

variable [ContractibleSpace Y]

lemma constant_map : ∃ b : Y, ∀ n : ℕ, mapH k (ContinuousMap.const Y b) n = LinearMap.id := by
  obtain ⟨b,hb⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  exact ⟨b,fun n => (induce_homotopic (ModuleCat.of k k) hb n).symm.trans (induce_id _ _ n)⟩

lemma scalar (x : H k Y 0) : ∃ c : k, c • oneH k Y = x := by
  let V := ModuleCat.of k k
  let L := constant Y V
  obtain ⟨b,h⟩ := constant_map (k := k) (Y := Y)
  obtain ⟨z,rfl⟩ := (D k Y).onto 0 L x
  refine ⟨z.val (ContinuousMap.const _ b),?_⟩
  apply Eq.trans _ (DFunLike.congr_fun (h 0) ((D k Y).toH 0 L z))
  change _ • (D k Y).toH 0 L ((D k Y).sectionCycle (scalarUnit k Y)) =
    induce V (ContinuousMap.const Y b) 0 ((D k Y).toH 0 L z)
  rw [← map_smul,induce_toH]
  apply congrArg ((D k Y).toH 0 L)
  apply Subtype.ext
  funext σ
  exact mul_one (show k from z.val (ContinuousMap.const _ b))

lemma positive {n : ℕ} (x : H k Y (n+1)) : x = 0 := by
  let V := ModuleCat.of k k
  let L := constant Y V
  obtain ⟨b,h⟩ := constant_map (k := k) (Y := Y)
  obtain ⟨z,rfl⟩ := (D k Y).onto (n+1) L x
  obtain ⟨y,hy,he⟩ := (data k Y).normal_representative z
  apply Eq.trans he.symm
  apply Eq.trans (DFunLike.congr_fun (h (n+1)) ((D k Y).toH (n+1) L y)).symm
  rw [mapH,induce_toH]
  apply Eq.trans _ (map_zero ((D k Y).toH (n+1) L))
  apply congrArg ((D k Y).toH (n+1) L)
  apply Subtype.ext
  funext σ
  exact normal_zero_of_factors hy (σ := (ContinuousMap.const Y b).comp σ)
    (m := 0) ⟨ContinuousMap.const _ b,OrderHom.const _ 0,rfl⟩ (Nat.succ_pos n)

theorem bijective : Function.Bijective (Algebra.ofId k (Total k Y)) := by
  constructor
  · intro c d h
    obtain ⟨b,hb⟩ := constant_map (k := k) (Y := Y)
    exact one_injective b (DirectSum.of_injective 0 (β := H k Y) h)
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | add x y hx hy =>
      obtain ⟨c,rfl⟩ := hx
      obtain ⟨d,rfl⟩ := hy
      exact ⟨c+d,map_add _ _ _⟩
    | of i x =>
      cases i with
      | zero =>
        obtain ⟨c,rfl⟩ := scalar x
        exact ⟨c,rfl⟩
      | succ i =>
        rw [positive x,map_zero]
        exact ⟨0,map_zero _⟩

def model (k : Type u) [Field k] (Y : Type v) [TopologicalSpace Y] [ContractibleSpace Y] :
    Model k Y k :=
  Model.ofAlgebraEquiv (AlgEquiv.ofBijective _ bijective).symm

lemma grade_zero (M : Model k Y k) : M.grade 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := M.equiv.surjective x
  obtain ⟨c,rfl⟩ := bijective (k := k) (Y := Y) |>.surjective z
  exact LinearMap.mem_range.mpr ⟨c • oneH k Y,rfl⟩

lemma grade_nonzero (M : Model k Y k) (i : ℤ) (hi : i ≠ 0) : M.grade i = ⊥ := by
  cases i with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero => exact (hi rfl).elim
    | succ n =>
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
      rw [positive z,map_zero]

lemma even (M : Model k Y k) (i : ℤ) (hi : Odd i) : M.grade i = ⊥ :=
  grade_nonzero M i (by rw [Int.odd_iff] at hi; omega)

end Contractible
end Monodromy.Singular.Fib
