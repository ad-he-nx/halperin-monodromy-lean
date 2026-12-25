module

public import ArbitraryMonodromy.SingularCellHomeo
public import ArbitraryMonodromy.SingularOcticCW
public import ArbitraryMonodromy.SingularTorusFibre

@[expose] public section

/-! The fibre of the Pell mapping torus is itself a finite CW complex. -/

noncomputable section
namespace Monodromy.Singular.Octic
open Topology Set MappingTorus

abbrev Y := Fib.fibre (proj pell) 0

def fibreCells : Cells Y := cells.transport (identify pell)

instance fibre_t2 : T2Space Y := (identify pell).t2Space

instance fibre_compact : CompactSpace Y := (identify pell).compactSpace

instance fibre_cw : CWComplex (Set.univ : Set Y) := fibreCells.cw

instance fibre_finiteCW : CWComplex.Finite (Set.univ : Set Y) := fibreCells.finiteCW

lemma fibre_no_higher (n : ℕ) (hn : 4 < n) :
    IsEmpty (RelCWComplex.cell (Set.univ : Set Y) n) := by
  change IsEmpty (fibreCells.Cell n)
  constructor
  rintro ⟨_,i,rfl,_⟩
  have h : (Cube.axes i).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact hn.not_ge h

end Monodromy.Singular.Octic
