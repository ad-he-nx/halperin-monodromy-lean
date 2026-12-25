module

public import ArbitraryMonodromy.SingularOcticMap

@[expose] public section

/-! Every nontrivial subgroup of the cyclic group of order eight
contains the involution acting as negation. Away from the finite set of
points of order dividing two, the orbit projection is a covering map. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology Set

def D : Set T := {x | ∀ i, x i + x i = 0}
def B : Set X := q '' D
def U : Set X := Bᶜ

lemma finite_D : D.Finite := by
  let t : Fin 4 → Set Base := fun _ => {a | (2:ℕ) • a = 0}
  have ht : ∀ i, (t i).Finite := fun _ => AddCircle.finite_torsion 1 (by decide)
  exact (Set.Finite.pi ht).subset fun x hx i _ => by
    change (2:ℕ) • x i = 0
    rw [two_smul,hx i]

lemma finite_B : B.Finite := finite_D.image _

instance discrete_D : DiscreteTopology D :=
  isDiscrete_iff_discreteTopology.mp finite_D.isDiscrete

instance discrete_B : DiscreteTopology B := by
  have := t1
  exact isDiscrete_iff_discreteTopology.mp finite_B.isDiscrete

lemma openU : IsOpen U := (closed_q D finite_D.isClosed).isOpen_compl

lemma fixed {x : T} {n : ℕ} (hn : 0 < n) (hn' : n < 8) (h : (rot ^ n) x = x) : x ∈ D := by
  have hp (r : ℕ) : (rot ^ (n*r)) x = x := by
    induction r with
    | zero => rw [mul_zero,pow_zero]; rfl
    | succ r ih => rw [Nat.mul_succ,pow_add,Homeomorph.mul_apply,h,ih]
  have ex : ∀ i : Fin 8, i.val ≠ 0 → ∃ r m : Fin 8, i.val*r.val = 4+8*m.val := by decide
  obtain ⟨r,m,he⟩ := ex ⟨n,hn'⟩ hn.ne'
  have e := hp r
  change n * r.val = 4 + 8*m.val at he
  rw [he,pow_add,pow_mul,rot_eight,one_pow,mul_one,rot_four] at e
  intro i
  exact neg_eq_iff_add_eq_zero.mp (congrFun e i)

lemma free {x : T} (hx : x ∉ D) : MulAction.stabilizer G x = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  obtain ⟨n,hn,he⟩ := powers g
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · exact Subtype.ext (he.symm.trans (pow_zero _))
  · exact (hx (fixed hp hn (by rw [he]; exact hg))).elim

lemma covering {W : Set X} (h : W ⊆ U) : IsCoveringMap (W.restrictPreimage q) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply (isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := T)).mono
  intro y hy
  obtain ⟨x,rfl⟩ := quotient_map.surjective y
  exact ⟨x,free (fun hx => h hy ⟨x,hx,rfl⟩),rfl⟩

end Monodromy.Singular.Octic
