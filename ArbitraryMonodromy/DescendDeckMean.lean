module

public import ArbitraryMonodromy.DescendDeckStep

@[expose] public section

/-! A torsion quotient of the deck group can be averaged out.
Invariant cochains descend to ordinary cochains and the equivariant
prism makes this averaging cohomologous to the identity. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LoopOps LocalSystems.SimplexData
variable {X J : Type} [TopologicalSpace X] {b : X} {U : Subgroup (G b)} {n : ℕ}

section
variable [Group J] (m : Mean ℚ J)

def collect (x : J → W b n) : W b n := fun s => m.map (fun j => x j s)

lemma collect_const (x : W b n) : collect m (fun _ => x) = x :=
  funext fun _ => m.constant _

lemma collect_sub (x y : J → W b n) :
    collect m (fun j => x j - y j) = collect m x - collect m y :=
  funext fun s => map_sub m.map (fun j => x j s) (fun j => y j s)

lemma collect_invt (x : J → W b n) (hx : ∀ j, Invt U (x j)) : Invt U (collect m x) := by
  intro t ht
  funext s
  exact congrArg m.map (funext fun j => congrFun (hx j t ht) s)

lemma collect_d [PathConnectedSpace X] (x : J → W b n) :
    d b n (collect m x) = collect m (fun j => d b n (x j)) := by
  funext s
  simp only [collect,d_apply]
  exact (m.sum_smul (fun i j => x j (face b s (omitAt n i))) (n+2)).symm

lemma collect_bd [PathConnectedSpace X] (x : J → W b n) (hx : ∀ j, Bd U (x j)) :
    Bd U (collect m x) := by
  cases n with
  | zero =>
    change ∀ j, x j = 0 at hx
    change collect m x = 0
    rw [funext hx,collect_const]
  | succ n =>
    change ∀ j, ∃ t, Invt U t ∧ d b n t = x j at hx
    choose t ht he using hx
    exact ⟨_,collect_invt m t ht,(collect_d m t).trans (congrArg (collect m) (funext he))⟩

end

def repQ (U : Subgroup (G b)) (j : G b ⧸ U) : G b := (QuotientGroup.mk_surjective j).choose

lemma repQ_spec (j : G b ⧸ U) : (repQ U j : G b ⧸ U) = j :=
  (QuotientGroup.mk_surjective j).choose_spec

variable [U.Normal] (μ : Mean ℚ (G b ⧸ U)) {x : W b n}

def average (x : W b n) := collect μ (fun j => T (repQ U j) n x)

lemma average_all (hx : Invt U x) : Invt ⊤ (average μ x) := by
  intro t _
  funext ⟨s,g⟩
  simp only [average,collect,T_apply]
  refine Eq.trans ?_ (μ.shift (t : G b ⧸ U) (fun j => x (s,g*repQ U j)))
  apply congrArg μ.map
  funext j
  apply hx.coset
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_mul,repQ_spec,repQ_spec,
    mul_assoc]

lemma average_id (hx : Invt ⊤ x) : average μ x = x := by
  have e (j) : T (repQ U j) n x = x := hx _ (by trivial)
  rw [average,funext e,collect_const]

variable [PathConnectedSpace X]

lemma average_d (x : W b n) : d b n (average μ x) = average μ (d b n x) := by
  simp only [average,collect_d μ,T_d]

lemma average_class (hm : Mobile b) (hx : Invt U x) (hd : d b n x = 0) :
    Bd U (x-average μ x) := by
  have h := collect_bd μ (fun j => Δ (repQ U j) n x)
    (fun j => delta_boundary hm (repQ U j) hx hd)
  simp only [Δ_val] at h
  rw [collect_sub μ (fun j => T (repQ U j) n x) (fun _ => x),collect_const] at h
  change Bd U (average μ x - x) at h
  cases n with
  | zero => exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  | succ n =>
    obtain ⟨y,hy,he⟩ := h
    exact ⟨-y,fun g hg => by rw [map_neg,hy g hg],by rw [map_neg,he,neg_sub]⟩

include μ in
theorem torsion_descent (hm : Mobile b) : Descent U where
  onto x hx hd := by
    have hc : d b _ (average μ x) = 0 := by
      rw [average_d,hd,average_id μ (invt_zero _)]
    obtain ⟨z,hz⟩ := (all_descent b).onto _ (average_all μ hx) hc
    exact ⟨z,(average_class μ hm hx hd).chain (hz.lower le_top)⟩
  ker z hz := by
    obtain ⟨t,ht,he⟩ := hz
    refine (all_descent b).ker z ⟨_,average_all μ ht,?_⟩
    rw [average_d,he]
    exact average_id μ (invt_copy z.val)

end Monodromy.Singular.Deck
