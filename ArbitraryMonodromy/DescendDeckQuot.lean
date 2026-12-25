module

public import ArbitraryMonodromy.DescendDeckFinite
public import ArbitraryMonodromy.DescendDeckHSpace

@[expose] public section

/-! The rational cohomology of the labelled singular complex is the
quotient by the ideal generated in degree one, when the fundamental
group has finite rational rank and its classes are tracks of
self-homotopies. Both hypotheses are local to the space under study. -/

noncomputable section
namespace Monodromy.Singular.Deck

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X} {n : ℕ}

lemma zero_iff (z : Z b n) : cls z = 0 ↔ Bd ⊥ z.val := by
  cases n with
  | zero =>
    constructor
    · exact fun h => congrArg Subtype.val ((D b).zero_injective _ (h.trans (map_zero _).symm))
    · intro h
      rw [show z = 0 from Subtype.ext h,map_zero]
  | succ n =>
    change (D b).toH (n+1) _ z = 0 ↔ _
    rw [LocalSystems.CochainData.zero_iff]
    exact ⟨fun ⟨x,h⟩ => ⟨x,invt_bot x,h⟩,fun ⟨x,_,h⟩ => ⟨x,h⟩⟩

lemma zero_inj (b : X) : Function.Injective (pull b 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (Singular.D ℚ X).onto 0 (Scalar.L ℚ X) x
  have h : copy b 0 z.val = 0 := (zero_iff (copyZ b 0 z)).mp hx
  have he : z = 0 := Subtype.ext (copy_injective b 0 (h.trans (map_zero _).symm))
  rw [he,map_zero]

variable (hm : Mobile b) [FiniteDimensional ℚ (Singular.H ℚ X 1)]
include hm

theorem onto (n : ℕ) : Function.Surjective (pull b n) := by
  intro x
  obtain ⟨z,rfl⟩ := (D b).onto n (Scalar.L ℚ Unit) x
  obtain ⟨y,hy⟩ := (descent hm ⊥).onto z.val (invt_bot _) z.property
  refine ⟨Scalar.cls y,?_⟩
  have h := (zero_iff (z-copyZ b n y)).mpr hy
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem kernel (n : ℕ) : LinearMap.ker (pull b (n+1)) = products X n := by
  refine le_antisymm ?_ (products_le b n)
  intro x hx
  obtain ⟨z,rfl⟩ := (Singular.D ℚ X).onto (n+1) (Scalar.L ℚ X) x
  exact (descent hm ⊥).ker z ((zero_iff (copyZ b _ z)).mp hx)

def equiv (n : ℕ) : (Singular.H ℚ X (n+1) ⧸ products X n) ≃ₗ[ℚ] H b (n+1) :=
  (Submodule.quotEquivOfEq _ _ (kernel hm n).symm).trans
    ((pull b (n+1)).quotKerEquivOfSurjective (onto hm _))

theorem equiv_apply (x : Singular.H ℚ X (n+1)) :
    equiv hm n ((products X n).mkQ x) = pull b (n+1) x := rfl

theorem bijective_zero : Function.Bijective (pull b 0) := ⟨zero_inj b,onto hm _⟩

theorem vanish_one : Subsingleton (H b 1) := by
  have e (x : H b 1) : x = 0 := by
    obtain ⟨y,rfl⟩ := onto hm 1 x
    exact pull_one b y
  exact ⟨fun x y => (e x).trans (e y).symm⟩

theorem finite (n : ℕ) [FiniteDimensional ℚ (Singular.H ℚ X n)] :
    FiniteDimensional ℚ (H b n) := Module.Finite.of_surjective _ (onto hm n)

end Monodromy.Singular.Deck
