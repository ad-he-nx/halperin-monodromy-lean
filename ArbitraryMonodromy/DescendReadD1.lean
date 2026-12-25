module

public import ArbitraryMonodromy.DescendLiftExtract

@[expose] public section

/-! The first differential on the geometric spectral sequence is the
singular coboundary on the tensor row, including degenerate faces. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


variable {s : Simplex X (p+1)}

def alternating (u : ℕ → AbsCycles π s L q) : AbsCycles π s L q :=
  ∑ i ∈ range (p+2), (-1:k)^i • u i

lemma alternating_val (u : ℕ → AbsCycles π s L q) :
    (alternating u).val = (∑ i ∈ range (p+2), (-1:k)^i • (u i).val :
      Lift π s q → L.obj (stalk s)) := by
  change ((D k π s).cycles q _).subtype (alternating u) = _
  rw [alternating,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem Shift.extract_d (h : Shift k π) (s : Simplex X (p+1))
    (z : (complex k π L).Z 1 (p,q)) (u : ℕ → AbsCycles π s L q)
    (hu : ∀ i, RelExact (subC π s (omitAt p i) (L.obj (stalk s)) (p+q)
      (observe π s L (p+q) z.val) - baseCup π (side s i) (L.obj (stalk s)) rfl
        (subC π s (omitAt p i) (L.obj (stalk s)) q (u i).val))) :
    h.extract L s q ((complex k π L).δ (firstRel p q) ((complex k π L).cl 1 _ z)) =
      (D k π s).toH q _ (alternating u) := by
  rw [Filtered.δ_cl,h.extract_spec]
  have H (r : ℕ) (e : p+1+q = r) :
      RelExact (observe π s L r ((complex k π L).d z.val) -
        baseCup π s (L.obj (stalk s)) e (alternating u).val) := by
    have hr : r = p+q+1 := by omega
    subst hr
    rw [observe_diff,alternating_val]
    exact d1 rfl (observe π s L (p+q) z.val) (fun i => (u i).val)
      (fun i _ => (u i).property) (fun i _ => hu i)
  exact H _ rfl

namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


theorem read_d (L : System k X) (p q : ℕ) (x : (complex k π L).E 1 (p,q)) :
    (base k X).d p (C.F.row L q) (C.read L p q x) =
      C.read L (p+1) q ((complex k π L).δ (firstRel p q) x) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  funext s
  change Simplex X (p+1) at s
  choose u hu hv using fun i => C.extendFace L s (omitAt p i) z
  have he := C.sh.extract_d s z u hu
  rw [read_apply,he,alternating,map_sum,map_sum]
  let ev : (Singular.C (p+1)).obj (C.F.row L q) →ₗ[k] (C.F.row L q).obj (stalk s) :=
    LinearMap.proj s
  have e := congrArg ev (d_sum (L := C.F.row L q) (n := p)
    (C.read L p q ((complex k π L).cl 1 _ z)))
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul]
  exact congrArg ((-1:k)^i • ·) (hv i)

end Calculation
end Monodromy.Singular.Lift
