module

public import ArbitraryMonodromy.DescendMeanRead
public import ArbitraryMonodromy.DescendMeanLoop

@[expose] public section

/-! The averaged part of the spectral sequence for a path fibration
with homotopic left and right translations. -/

noncomputable section
namespace Monodromy.Singular.LoopOps.Mean
open BasedPath CategoryTheory Fib Fib.SerreLifting Scalar
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}
    (m : Mean k (FundamentalGroup X b))

def proj : Filtered.Hom (T k (endpoint b)) (T k (endpoint b)) :=
  m.action (fun g => left (rep g))

def vert (n : ℕ) :
    H k (fibre (endpoint b) b) n →ₗ[k] H k (fibre (endpoint b) b) n :=
  m.onH.comp (LinearMap.pi fun g => mapH k ((left (rep g)).vert b) n)

lemma vert_back (z : H k (fibre (endpoint b) b) n) :
    back k b n (m.vert n z) = m.average n (back k b n z) := by
  let a := (loops b).symm.toContinuousMap
  change mapH k a n (m.onH (fun g => mapH k ((left (rep g)).vert b) n z)) = _
  rw [m.onH_map,m.average_apply]
  exact congrArg m.onH (funext fun g => left_op (rep g) z)

lemma avg_move (hc : Central b) (g : FundamentalGroup X b) (z : H k (fibre (endpoint b) b) n) :
    m.average n (back k b n (((disk b).serre.condition k).move g.asHom n z)) =
      m.average n (back k b n z) := by
  let p := rep g
  have he : op k n g = mapH k (post p) n :=
    induce_homotopic (ModuleCat.of k k) (hc p) n
  rw [←m.average_right g,he,←tag_rep g]
  exact congrArg (m.average n) (post_transport p z)

variable [PathConnectedSpace X] {V : ModuleCat k}

def row (hc : Central b) (e : H k (K b) n ≃ₗ[k] V) :
    Portion (endpoint b) (Singular.constant X V) n m.proj := by
  let r := e.toLinearMap.comp ((mapH k (inc (K b)) n).comp
    ((m.average n).comp (back k b n).toLinearMap))
  refine RelativeRead.portion (disk b).serre b r m.proj (m.vert n)
    (fun p x s => m.read_action (fun g => left (rep g)) (disk b).serre b x s) ?_ ?_ ?_ ?_
  · intro y
    obtain ⟨z,hz⟩ := m.average_onto (e.symm y)
    obtain ⟨w,rfl⟩ := (back k b n).surjective z
    exact ⟨w,(congrArg e hz).trans (e.apply_symm_apply y)⟩
  · intro x
    change e (mapH k (inc (K b)) n (m.average n (back k b n x))) = 0 ↔ _
    rw [e.map_eq_zero_iff,m.average_zero,←m.vert_back,(back _ _ _).map_eq_zero_iff]
  · intro x
    simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,m.vert_back]
    rw [m.average_fix (fun g => m.average_left g _)]
  · intro g x
    simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,m.avg_move hc]

def step (m : Mean k (FundamentalGroup X b)) (hc : Central b) (van : ∀ i : ℕ, i < n → Subsingleton (H k (K b) (i+1))) :
    H k (K b) (n+1) ≃ₗ[k] H k X (n+2) := by
  have := BasedPath.contractible b
  let e : H k (K b) 0 ≃ₗ[k] k :=
    (LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (oneH k (K b)))
      ⟨Contractible.one_injective (Classical.arbitrary (K b)),degree_zero⟩).symm
  let V := ModuleCat.of k (H k (K b) (n+1))
  let a := m.row (V := V) (n := n+1) hc (LinearEquiv.refl k _)
  let d := m.row (V := ModuleCat.of k k) hc e
  exact (constantSections b V).symm.trans ((a.range 0).symm.trans
    ((transferImage m.proj (missing van)).trans (d.range (n+2))))

end Monodromy.Singular.LoopOps.Mean
