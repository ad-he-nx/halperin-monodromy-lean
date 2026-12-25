module

public import ArbitraryMonodromy.DescendScalarRead
public import ArbitraryMonodromy.DescendPrev

@[expose] public section

/-! E₂ on the first column for a simply connected base. No finite
dimensionality or connectedness hypothesis on the fibre is used. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset Convexity
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X) {p q : ℕ}

lemma read_constant (z : (T k π).E 1 (0,q))
    (hz : (T k π).δ (firstRel 0 q) z = 0) (s : Simplex X 0) :
    h.read b k 0 q z s = h.read b k 0 q z (ContinuousMap.const _ b) := by
  let γ := PathConnectedSpace.somePath b (s (first 0))
  have e0 : omitAt 0 0 = vertex 1 := by ext i; rw [show i = 0 by omega];rfl
  have e1 : omitAt 0 1 = vertex 0 := by ext i; rw [show i = 0 by omega];rfl
  have ht : (asSimplex γ).comp (onDelta (vertex 1)) = s := by
    rw [onDelta_vertex]
    apply ContinuousMap.ext
    intro p
    rw [show p = first 0 from (inferInstance : Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _]
    exact asSimplex_target γ
  have hs : (asSimplex γ).comp (onDelta (vertex 0)) = ContinuousMap.const (Delta 0) b := by
    rw [onDelta_vertex]
    exact ContinuousMap.ext fun _ => asSimplex_source γ
  have e := h.read_d b (p := 0) (q := q) z (asSimplex γ)
  rw [hz,map_zero] at e
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,one_smul,
    pow_one,neg_smul,e0,e1,ht,hs,Pi.zero_apply] at e
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg,eq_comm])

omit [SimplyConnectedSpace X] in
lemma no_previous (π : C(Y,X)) (k : Type u) [Field k] (q : ℕ) :
    Subsingleton ((T k π).E 1 (-1,q)) :=
  ModuleCat.isZero_iff_subsingleton.mp (quadrant π (Scalar.L k X) _ _ _ (.inl (by decide)))

def columnMap (k : Type u) [Field k] (q : ℕ) :
    (T k π).E (1+1) (0,q) →ₗ[k] H k (fibre π b) q :=
  let R := retreat
    (A := T k π) (show Rel 1 (-1,q) (0,q) from sumIndex (by decide) (by omega)) (no_previous π k q)
  ((LinearMap.proj (ContinuousMap.const (Delta 0) b)).comp (h.read b k 0 q)).comp R

lemma column_bijective (k : Type u) [Field k] (q : ℕ) :
    Function.Bijective (h.columnMap b k q) := by
  have rel : Rel 1 (-1,q) (0,q) := sumIndex (by decide) (by omega)
  constructor
  · intro x y he
    apply retreat_injective (A := T k π) rel (no_previous π k q)
    apply h.read_inj b k 0 q
    funext s
    rw [h.read_constant b _ (retreat_cycle (A := T k π) rel (no_previous π k q) (firstRel 0 q) x),
      h.read_constant b _ (retreat_cycle (A := T k π) rel (no_previous π k q) (firstRel 0 q) y)]
    exact he
  · intro a
    obtain ⟨z,hz⟩ := (h.read_normal b (p := 0) (fun _ => a)).mpr (by
      intro s hs
      exact (hs ⟨Factors.self _,by omega⟩).elim)
    have hδ : (T k π).δ (firstRel 0 q) z = 0 := by
      apply h.read_inj b k 1 q
      funext s
      rw [read_d,map_zero,hz]
      simp [sum_range_succ]
    obtain ⟨x,hx⟩ := lift_cycle (firstRel 0 q) z hδ
    refine ⟨(T k π).cl (1+1) _ x,?_⟩
    change h.read b k 0 q ((T k π).forgetZ 1 _ x) (ContinuousMap.const _ b) = _
    rw [hx,hz]

def column (k : Type u) [Field k] (q : ℕ) :
    (T k π).E (1+1) (0,q) ≃ₗ[k] H k (fibre π b) q :=
  LinearEquiv.ofBijective _ (h.column_bijective b k q)

end Monodromy.Singular.Fib.SerreLifting
