module

public import ArbitraryMonodromy.DescendLiftExtract
public import ArbitraryMonodromy.LiftRule

@[expose] public section

/-! Transporting the relative product formula to the coefficient
row gives the first-page cup formula with the Koszul sign. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


variable {L'' : System k X} {r t : ℕ}

lemma normalized_id (x : Cochains L p) :
    Normalized x ↔ x ∈ filtration (ContinuousMap.id X) p p L := by
  rw [normalized_iff]
  constructor
  · intro h σ m hm hf
    exact h σ (fun H => H.2 m (by omega) hf)
  · intro h σ hs
    by_contra hx
    exact hs ⟨Factors.self _,fun m hm hf => hx (h σ m (by omega) hf)⟩

lemma normalized_product (c : LocalSystems.Pair L L' L'') (e : p+r=t)
    (a : k) {x : Cochains L p} {y : Cochains L' r} (hx : Normalized x) (hy : Normalized y) :
    Normalized (L := L'') (n := t) (a • (base k X).cup c p r t e x y) := by
  apply (normalized_id _).mpr
  apply Submodule.smul_mem
  have E : (t : ℤ) = ↑p + ↑r := by omega
  rw [E]
  exact filt_cup _ c e ((normalized_id x).mp hx) ((normalized_id y).mp hy)

namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


theorem read_cup (rule : C.ProductRule) (gr : C.F.Graded)
    (c : LocalSystems.Pair L L' L'') (e : p+r=t)
    (x : (complex k π L).E 1 (p,q)) (y : (complex k π L').E 1 (r,j)) :
    C.read L'' t (q+j) ((pairing π k c).onE 1
        (FirstFormula.sumNat e (Int.natCast_add q j).symm) x y) =
      Serre.sign k ((q : ℤ)*r) • (base k X).cup
        (Fibre.pair gr c (Int.natCast_add q j).symm) p r t e (C.read L p q x) (C.read L' r j y) := by
  refine normalized_ext (C.read_normal _) (normalized_product _ e _ (C.read_normal x)
    (C.read_normal y)) ?_
  intro a
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨w,rfl⟩ := Filtered.repr y
  obtain ⟨u,hu,Eu⟩ := C.extendFace L a.val (front e) z
  obtain ⟨v,hv,Ev⟩ := C.extendFace L' a.val (back e) w
  have E := rule c e a.val a.property z w u v hu hv
  change C.read L'' t (q+j) ((complex k π L'').cl 1 _ (prodZ c e z w)) a.val =
    Serre.sign k ((q : ℤ)*r) • (Fibre.pair gr c (Int.natCast_add q j).symm).bil
      (stalk a.val) (pull (C.F.row L q) (front e) (C.read L p q ((complex k π L).cl 1 _ z)) a.val)
        (pull (C.F.row L' j) (back e) (C.read L' r j ((complex k π L').cl 1 _ w)) a.val)
  rw [read_apply,E,map_smul,Eu,Ev,← Int.natCast_mul,CochainData.sign_nat]
  exact congrArg ((-1:k)^(q*r) • ·) (C.B.liftEquiv_cup C.h C.ha c a.val _ _)

end Calculation
end Monodromy.Singular.Lift
