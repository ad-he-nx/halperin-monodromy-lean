module

public import ArbitraryMonodromy.DescendUCTRow
public import ArbitraryMonodromy.SingularLifting

@[expose] public section

/-! Identification of cohomology over a simplex with the tensor
row at any point in that simplex. Naturality in the coefficient
system and cup compatibility hold before using any lifting hypothesis. -/

noncomputable section
namespace Monodromy.Singular.UCT
open TensorProduct
universe u v w
variable {k : Type u} [Field k] {Y : Type v} [TopologicalSpace Y]
    {Z : Type w} [TopologicalSpace Z]

theorem induce_bijective (f : C(Y,Z)) (n : ℕ) (V : ModuleCat.{u} k)
    [FiniteDimensional k (H k Y n)] (hf : Function.Bijective (mapH k f n)) :
    Function.Bijective (induce V f n) := by
  let e := LinearEquiv.ofBijective _ hf
  let : FiniteDimensional k (H k Z n) := e.symm.finiteDimensional
  let g := ((equiv Z n V).symm.trans (TensorProduct.congr (LinearEquiv.refl k V) e)).trans
    (equiv Y n V)
  have he : induce V f n = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (equiv Z n V).surjective x
    rw [equiv_pullback,LinearEquiv.coe_toLinearMap]
    simp only [g,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  rw [he]
  exact g.bijective

end Monodromy.Singular.UCT

namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


variable [∀ x, FiniteDimensional k (A x)] {m : ℕ}

def read (L : System k X) (s : Simplex X m) (t : Delta m) (n : ℕ) :
    Ordinary (L.obj ⟨s t⟩) (Over π s) n →ₗ[k] ((M.toFibre h).row L n).obj ⟨s t⟩ :=
  (M.rowEquiv h L n ⟨s t⟩).symm.toLinearMap.comp
    (induce (L.obj ⟨s t⟩) (incl π s t rfl) n)

lemma read_apply (L : System k X) (s : Simplex X m) (t : Delta m) (n : ℕ)
    (a : Ordinary (L.obj ⟨s t⟩) (Over π s) n) :
    M.rowEquiv h L n ⟨s t⟩ (M.read h L s t n a) = induce (L.obj ⟨s t⟩) (incl π s t rfl) n a :=
  LinearEquiv.apply_symm_apply _ _

theorem read_bijective (L : System k X) (s : Simplex X m) (t : Delta m) (n : ℕ)
    (he : Function.Bijective (mapH k (incl π s t rfl) n)) :
    Function.Bijective (M.read h L s t n) := by
  have := (M ⟨s t⟩).finite_degree n
  exact (M.rowEquiv h L n ⟨s t⟩).symm.bijective.comp
    (UCT.induce_bijective (incl π s t rfl) n (L.obj ⟨s t⟩) he)

def simplexEquiv (hl : Hurewicz π) (L : System k X) (s : Simplex X m) (t : Delta m) (n : ℕ) :
    Ordinary (L.obj ⟨s t⟩) (Over π s) n ≃ₗ[k] ((M.toFibre h).row L n).obj ⟨s t⟩ :=
  LinearEquiv.ofBijective _ (M.read_bijective h L s t n (hl.simplex k s t n))

lemma read_tmul (L : System k X) (s : Simplex X m) (t : Delta m) (n : ℕ)
    (v : L.obj ⟨s t⟩) (a : H k (Over π s) n) :
    M.read h L s t n (UCT.extend (Over π s) n (L.obj ⟨s t⟩) (v ⊗ₜ[k] a)) =
      v ⊗ₜ[k] (M ⟨s t⟩).degree n (mapH k (incl π s t rfl) n a) := by
  apply (M.rowEquiv h L n ⟨s t⟩).injective
  rw [read_apply,UCT.induce_extend,map_tmul,LinearMap.id_apply]
  exact (M.rowEquiv_tmul h L n ⟨s t⟩ v _).symm

lemma read_natural (f : L ⟶ L') (s : Simplex X m) (t : Delta m) (n : ℕ)
    (a : Ordinary (L.obj ⟨s t⟩) (Over π s) n) :
    M.read h L' s t n (UCT.hom (Over π s) n (f.app ⟨s t⟩).hom a) =
      (((M.toFibre h).rowMap f n).app ⟨s t⟩).hom (M.read h L s t n a) := by
  apply (M.rowEquiv h L' n ⟨s t⟩).injective
  rw [read_apply,← rowEquiv_natural,read_apply,UCT.induce_hom]

lemma read_cup (c : Pair L L' L'') (s : Simplex X m) (t : Delta m) {i j : ℕ}
    (a : Ordinary (L.obj ⟨s t⟩) (Over π s) i)
    (b : Ordinary (L'.obj ⟨s t⟩) (Over π s) j) :
    M.read h L'' s t (i+j) (UCT.cup (c.bil ⟨s t⟩) a b) =
      (Fibre.pair (M.graded h) c (Int.natCast_add i j).symm).bil ⟨s t⟩
        (M.read h L s t i a) (M.read h L' s t j b) := by
  apply (M.rowEquiv h L'' (i+j) ⟨s t⟩).injective
  rw [read_apply,← rowEquiv_cup,read_apply,read_apply]
  exact preH_cup (incl π s t rfl) (UCT.pair (Over π s) (c.bil ⟨s t⟩)) rfl a b

end Monodromy.Singular.Fib.Bundle
