module

public import ArbitraryMonodromy.SingularOcticCube
public import ArbitraryMonodromy.SingularOcticSimple

@[expose] public section

/-! The orbit space is a simply connected compact Hausdorff finite CW
complex. Its cubical decomposition has no cells in dimensions above four. -/

noncomputable section
namespace Monodromy.Singular.Octic
open Topology Set

lemma compact : CompactSpace X := inferInstance

instance t2 : T2Space X := by
  have := t1
  constructor
  intro x y he
  have hd : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) :=
    Set.disjoint_left.mpr fun _ hx hy => he ((show q _ = x from hx).symm.trans hy)
  obtain ⟨A,C,hA,hC,hx,hy,h⟩ :=
    normal_separation (isClosed_singleton.preimage q.continuous)
      (isClosed_singleton.preimage q.continuous) hd
  refine ⟨(q '' Aᶜ)ᶜ,(q '' Cᶜ)ᶜ,(closed_q _ hA.isClosed_compl).isOpen_compl,
    (closed_q _ hC.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨z,hz,hzx⟩
    exact hz (hx hzx)
  · rintro ⟨z,hz,hzy⟩
    exact hz (hy hzy)
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨z,rfl⟩ := quotient_map.surjective w
    have hz : z ∈ A := by by_contra hn; exact hw ⟨z,hn,rfl⟩
    have hz' : z ∈ C := by by_contra hn; exact hw' ⟨z,hn,rfl⟩
    exact Set.disjoint_left.mp h hz hz'

def cells : Cells X where
  dim := Cube.dim
  label := Cube.Block
  finite := inferInstance
  degree := Cube.degree
  stratum := Cube.stratum
  partition := Cube.partition
  cover := Cube.union
  dimension := Cube.dim_mem
  coord := Cube.chart
  interior := Cube.interior
  injective := Cube.inj_on
  boundary := Cube.boundary

instance cw : CWComplex (Set.univ : Set X) := cells.cw

instance finiteCW : CWComplex.Finite (Set.univ : Set X) := cells.finiteCW

lemma no_higher_cells (n : ℕ) (hn : 4 < n) :
    IsEmpty (RelCWComplex.cell (Set.univ : Set X) n) := by
  change IsEmpty (cells.Cell n)
  constructor
  rintro ⟨_,i,rfl,_⟩
  have h : (Cube.axes i).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact hn.not_ge h

end Monodromy.Singular.Octic
