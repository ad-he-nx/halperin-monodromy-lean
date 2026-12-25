module

public import ArbitraryMonodromy.Descend
public import ArbitraryMonodromy.DescendFilteredProduct
public import ArbitraryMonodromy.FilteredLimit

@[expose] public section

/-! The projection of total cycles onto cohomology. The kernel consists
exactly of homogeneous coboundaries. This identifies the abutment without
an independent convergence hypothesis. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


namespace Filtration
variable {D} (P : D.Filtration) (L : System k X)

lemma bounded (full : ∀ i, P.F 0 i L = ⊤)
    (sep : ∀ p (i : ℕ), (i : ℤ) < p → P.F p i L = ⊥) : (P.filtered L).Bounded where
  full {p n} h := by
    refine le_antisymm ?_ ((P.filtered L).mono h)
    intro x hx i
    exact ⟨by rw [full]; trivial,(hx i).2⟩
  zero {p n} h := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply funext
    intro i
    by_cases hi : (i : ℤ) = n
    · have he := (hx i).1
      rw [sep p i (by omega)] at he
      exact he
    · exact (hx i).2 hi

variable (n : ℕ)

def unpack : (P.filtered L).cycles n →ₗ[k] D.cycles n L where
  toFun x := ⟨x.val n, by
    have e : D.diff (L := L) x.val = 0 := x.property.2
    exact congrFun e (n+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unpack_val (x : (P.filtered L).cycles n) : (P.unpack L n x).val = x.val n := rfl

lemma unpack_pack (x : (P.filtered L).cycles n) :
    D.pack L n (P.unpack L n x).val = x.val :=
  P.pack_repr (p := 0) x.property.1

def proj : (P.filtered L).cycles n →ₗ[k] D.Group n L := (D.toH n L).comp (P.unpack L n)

lemma proj_apply (x : (P.filtered L).cycles n) :
    P.proj L n x = D.toH n L (P.unpack L n x) := rfl

variable (full : ∀ i, P.F 0 i L = ⊤)
include full

lemma proj_surj : Function.Surjective (P.proj L n) := by
  intro y
  obtain ⟨x,rfl⟩ := D.onto n L y
  have hf := P.pack_mem (L := L) (p := 0) (n := n) (i := n) rfl (x := x.val) (by rw [full]; trivial)
  have hc : D.diff (D.pack L n x.val) = 0 := by
    rw [D.diff_pack,show D.d n L x.val = 0 from x.property,map_zero]
  refine ⟨⟨D.pack L n x.val,hf,hc⟩,?_⟩
  rw [P.proj_apply]
  apply congrArg (D.toH n L)
  exact Subtype.ext (D.pack_same n x.val)

lemma proj_exact (x : (P.filtered L).cycles n) :
    P.proj L n x = 0 ↔ ∃ z ∈ (P.filtered L).F 0 ((n : ℤ)-1), (P.filtered L).d z = x.val := by
  rw [P.proj_apply]
  cases n with
  | zero =>
    constructor
    · intro h
      have e : P.unpack L 0 x = 0 := D.zero_injective L (h.trans (map_zero _).symm)
      refine ⟨0,Submodule.zero_mem _,?_⟩
      exact (map_zero _).trans (by
        have h' := P.unpack_pack L 0 x
        rw [e,Submodule.coe_zero,map_zero] at h'
        exact h')
    · rintro ⟨z,_,e⟩
      have hz : P.unpack L 0 x = 0 :=
        Subtype.ext ((congrFun e 0).symm.trans (D.diff_zero (L := L) z))
      rw [hz,map_zero]
  | succ n =>
    rw [D.zero_iff]
    constructor
    · rintro ⟨z,hz⟩
      have hf := P.pack_mem (L := L) (p := 0) (n := (↑n.succ : ℤ)-1) (i := n) (by omega)
        (x := z) (by rw [full]; trivial)
      refine ⟨D.pack L n z,hf,?_⟩
      change D.diff (D.pack L n z) = _
      rw [D.diff_pack,hz]
      exact P.unpack_pack L _ x
    · rintro ⟨z,_,e⟩
      exact ⟨z n,congrFun e (n+1)⟩

def natAbutment : (P.filtered L).Abutment n ((D.cohomology.H n).obj L) where
  proj := P.proj L n
  surj := P.proj_surj L n full
  exact := P.proj_exact L n full

def abutment (t : ℤ) : (P.filtered L).Abutment t ((D.cohomology.H t).obj L) := by
  cases t with
  | ofNat n => exact P.natAbutment L n full
  | negSucc i =>
    have zero := D.negative (Int.negSucc i) (by omega) L
    refine ⟨0,fun y => ⟨0,zero.elim _ _⟩,?_⟩
    intro x
    have hx : x.val = 0 := P.zero_negative (L := L) (p := 0) (n := Int.negSucc i)
      (by omega) x.property.1
    exact iff_of_true rfl ⟨0,Submodule.zero_mem _,(map_zero _).trans hx.symm⟩

end Filtration
end Monodromy.LocalSystems.CochainData
