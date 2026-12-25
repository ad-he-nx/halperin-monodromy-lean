module

public import ArbitraryMonodromy.DescendScalarFace

@[expose] public section

/-! E₁ with scalar coefficients over a simply connected base. Each row
is the normalized cochain complex with values in the actual fibre
cohomology, with no bound on its dimension. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X) {p m q : ℕ}

abbrev T (k : Type u) [Field k] (π : C(Y,X)) := complex k π (Scalar.L k X)

def read (k : Type u) [Field k] (p q : ℕ) :
    (T k π).E 1 (p,q) →ₗ[k] (Simplex X p → H k (fibre π b) q) :=
  LinearMap.pi fun s => (h.toBase b k s q).toLinearMap.comp
    ((h.shift k).extract (Scalar.L k X) s q)

lemma read_apply (z : (T k π).E 1 (p,q)) (s : Simplex X p) :
    h.read b k p q z s = h.toBase b k s q ((h.shift k).extract (Scalar.L k X) s q z) := rfl

lemma read_cell (z : (T k π).E 1 (p,q)) (c : Cell X p) :
    h.read b k p q z c.val = h.toBase b k c.val q ((h.shift k).equiv c (Scalar.L k X) q
      (block π (Scalar.L k X) p q c z)) := by
  rw [read_apply,Lift.Shift.extract_cell]

lemma read_inj (k : Type u) [Field k] (p q : ℕ) :
    Function.Injective (h.read b k p q) := by
  intro x y he
  apply (firstEquiv π (Scalar.L k X) p q).injective
  funext c
  have H := congrFun he c.val
  rw [read_cell,read_cell] at H
  exact ((h.shift k).equiv c (Scalar.L k X) q).injective ((h.toBase b k c.val q).injective H)

lemma read_normal (x : Simplex X p → H k (fibre π b) q) :
    (∃ z, h.read b k p q z = x) ↔ ∀ s, ¬ExactDim s p → x s = 0 := by
  constructor
  · rintro ⟨z,rfl⟩ s hs
    rw [read_apply,Lift.Shift.extract_deg _ hs,map_zero]
  · intro hx
    let L := Scalar.L k X
    obtain ⟨z,hz⟩ := block_surjective π L p q (fun c =>
      ((h.shift k).equiv c L q).symm ((h.toBase b k c.val q).symm (x c.val)))
    refine ⟨z,funext fun s => ?_⟩
    by_cases hs : ExactDim s p
    · have he := h.read_cell b (k := k) (p := p) (q := q) z ⟨s,hs⟩
      rw [hz,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
      exact he
    · rw [read_apply,Lift.Shift.extract_deg _ hs,map_zero,hx s hs]

lemma extendFace (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (z : (T k π).Z 1 (m,q)) :
    ∃ u : Lift.AbsCycles π s (Scalar.L k X) q,
      Lift.RelExact (Lift.subC π s f (ModuleCat.of k k) (m+q)
        (Lift.observe π s (Scalar.L k X) (m+q) z.val) -
        Lift.baseCup π (s.comp (onDelta f)) (ModuleCat.of k k) rfl
          (Lift.subC π s f (ModuleCat.of k k) q u.val)) ∧
      h.read b k m q ((T k π).cl 1 _ z) (s.comp (onDelta f)) =
        h.toBase b k s q ((Lift.D k π s).toH q _ u) := by
  let L := Scalar.L k X
  let V := ModuleCat.of k k
  obtain ⟨y,hy⟩ := (h.sub_bijective s f V q).surjective
    ((h.shift k).extract L (s.comp (onDelta f)) q ((T k π).cl 1 _ z))
  obtain ⟨u,rfl⟩ := (Lift.D k π s).onto q _ y
  refine ⟨u,?_,?_⟩
  · have H := ((h.shift k).extract_spec (s.comp (onDelta f)) z
      (Lift.subCycles π s f V q u)).mp hy.symm
    erw [← Lift.observed_sub (π := π) s L f z.val (m+q)]
    exact H
  · rw [read_apply,←hy]
    exact h.toBase_face b s f _

theorem read_d (x : (T k π).E 1 (p,q)) (s : Simplex X (p+1)) :
    h.read b k (p+1) q ((T k π).δ (firstRel p q) x) s =
      ∑ i ∈ range (p+2), (-1:k)^i • h.read b k p q x (s.comp (onDelta (omitAt p i))) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  choose u hu hv using fun i => h.extendFace b s (omitAt p i) z
  have he := (h.shift k).extract_d s z u hu
  rw [read_apply,he,Lift.alternating,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,hv]
  rfl

end Monodromy.Singular.Fib.SerreLifting
