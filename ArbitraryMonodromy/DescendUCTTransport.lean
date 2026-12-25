module

public import ArbitraryMonodromy.DescendUCTSimplex

@[expose] public section

/-! The comparison over a simplex intertwines restriction along
simplex maps with parallel transport in the tensor row. -/

noncomputable section
namespace Monodromy.Singular.Fib.Bundle
open LocalSystems CategoryTheory TensorProduct
universe u v w z
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (M : Bundle π k A) (h : Condition k π) {L L' L'' : System k X}
    {x y : FundamentalGroupoid X}


variable {m p : ℕ}

lemma move_edge (s : Simplex X p) (a b : Delta p) (n : ℕ) (u : H k (Over π s) n) :
    h.move (edge s a b) n (mapH k (incl π s a rfl) n u) =
      mapH k (incl π s b rfl) n u := by
  let r := PathConnectedSpace.somePath a b
  let γ := r.map s.continuous
  have E := h.transport_lift s γ r.toContinuousMap (fun _ => rfl) u
  have h₀ : r.toContinuousMap 0 = a := r.source
  have h₁ : r.toContinuousMap 1 = b := r.target
  rw [restrict_eq s h₀ _ rfl,restrict_eq s h₁ _ rfl] at E
  exact E

variable [∀ x, FiniteDimensional k (A x)]

def restrictAlong (π : C(E,X)) (s : Simplex X p) (f : C(Delta m,Delta p)) :
    C(Over π (s.comp f),Over π s) :=
  lift π s (s.comp f) f (fun _ => rfl)

theorem read_restrict (L : System k X) (s : Simplex X p) (f : C(Delta m,Delta p))
    (t : Delta m) (n : ℕ) (u : Ordinary (L.obj ⟨s (f t)⟩) (Over π s) n) :
    M.read h L (s.comp f) t n (induce _ (restrictAlong π s f) n u) =
      M.read h L s (f t) n u := by
  apply (M.rowEquiv h L n ⟨s (f t)⟩).injective
  change M.rowEquiv h L n ⟨(s.comp f) t⟩ _ = _
  rw [read_apply,read_apply,← LinearMap.comp_apply,← induce_comp]
  rfl

theorem read_transport (L : System k X) (s : Simplex X p) (a b : Delta p) (n : ℕ)
    (he : Function.Bijective (mapH k (incl π s a rfl) n))
    (u : Ordinary (L.obj ⟨s a⟩) (Over π s) n) :
    M.read h L s b n (UCT.hom (Over π s) n (L.map (edge s a b)).hom u) =
      (((M.toFibre h).row L n).map (edge s a b)).hom (M.read h L s a n u) := by
  let e := LinearEquiv.ofBijective _ he
  let : FiniteDimensional k (H k (fibre π (s a)) n) := (M ⟨s a⟩).finite_degree n
  let : FiniteDimensional k (H k (Over π s) n) := e.symm.finiteDimensional
  obtain ⟨u,rfl⟩ := UCT.surjective (Over π s) n (L.obj ⟨s a⟩) u
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v z =>
    rw [UCT.natural_tmul,read_tmul,read_tmul]
    change _ = (L.map (edge s a b)).hom v ⊗ₜ[k] (M.toFibre h).gradeMap (edge s a b) n
      ((M ⟨s a⟩).degree n (mapH k (incl π s a rfl) n z))
    rw [M.gradeMap_degree,move_edge]
    rfl

theorem read_change (L : System k X) (s : Simplex X p) (f : C(Delta m,Delta p))
    (a : Delta p) (b : Delta m) (n : ℕ)
    (he : Function.Bijective (mapH k (incl π s a rfl) n))
    (u : Ordinary (L.obj ⟨s a⟩) (Over π s) n) :
    M.read h L (s.comp f) b n
      (UCT.hom _ n (L.map (edge s a (f b))).hom (induce _ (restrictAlong π s f) n u)) =
      (((M.toFibre h).row L n).map (edge s a (f b))).hom (M.read h L s a n u) := by
  rw [← UCT.induce_hom]
  exact (M.read_restrict h L s f b n (UCT.hom _ n (L.map (edge s a (f b))).hom u)).trans
    (M.read_transport h L s a (f b) n he u)

end Monodromy.Singular.Fib.Bundle
