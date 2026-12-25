module

public import ArbitraryMonodromy.DescendScalarRead
public import ArbitraryMonodromy.DescendSphereModel
public import ArbitraryMonodromy.FirstCollapse

@[expose] public section

/-! E₂ on the bottom row for a simply connected base and connected
fibre. No finiteness condition on singular cohomology is needed. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X)
    [PathConnectedSpace (fibre π b)] (k : Type u) [Field k]

def scalarIso : H k (fibre π b) 0 ≃ₗ[k] k :=
  (LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (oneH k (fibre π b)))
    ⟨Contractible.one_injective (Classical.arbitrary (fibre π b)),degree_zero⟩).symm

def lower (p : ℕ) : (T k π).E 1 (p,0) →ₗ[k] (Simplex X p → k) :=
  LinearMap.pi fun s => (scalarIso (π := π) b k).toLinearMap.comp
    ((LinearMap.proj s).comp (h.read b k p 0))

lemma lower_apply (p : ℕ) (x : (T k π).E 1 (p,0)) (s : Simplex X p) :
    h.lower b k p x s = scalarIso (π := π) b k (h.read b k p 0 x s) := rfl

lemma lower_chain (p : ℕ) (x : (T k π).E 1 (p,0)) :
    Scalar.d (h.lower b k p x) = h.lower b k (p+1) ((T k π).δ (firstRel p 0) x) := by
  funext s
  rw [lower_apply,read_d,map_sum]
  unfold Scalar.d
  rw [ordinaryD_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

lemma lower_image (p : ℕ) (x : Cochains (Scalar.L k X) p) :
    (∃ z, h.lower b k p z = x) ↔ Normalized x := by
  rw [normalized_iff]
  constructor
  · rintro ⟨z,rfl⟩ s hs
    have hz := (h.read_normal b (h.read b k p 0 z)).mp ⟨z,rfl⟩
    rw [lower_apply,hz s hs,map_zero]
  · intro hx
    let V := scalarIso (π := π) b k
    obtain ⟨z,hz⟩ := (h.read_normal b (fun s => V.symm (x s))).mpr
      (fun s hs => by rw [hx s hs]; exact map_zero _)
    refine ⟨z,funext fun s => ?_⟩
    exact (congrArg V (congrFun hz s)).trans (V.apply_symm_apply _)

def bottomRow : FirstRow π (Scalar.L k X) (Scalar.L k X) 0 where
  read := h.lower b k
  injective p := by
    intro x y he
    apply h.read_inj b k p 0
    exact funext fun s => (scalarIso (π := π) b k).injective (congrFun he s)
  image := h.lower_image b k
  chain := h.lower_chain b k

def bottom (p : ℕ) : (T k π).E 2 (p,0) ≃ₗ[k] H k X p :=
  LinearEquiv.ofBijective _ ((h.bottomRow b k).bijective (normalization k X) p)

end Monodromy.Singular.Fib.SerreLifting
