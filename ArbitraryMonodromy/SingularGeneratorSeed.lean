module

public import ArbitraryMonodromy.SingularGeneratorStep

@[expose] public section

/-! Initial stage of the simply connected Sullivan construction. The
subalgebra of constants compares correctly through degree one. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (B : DGA k) {i j l : ℕ}

structure SimplyConnected : Prop where
  unit_ne : B.unit ≠ 0
  constants (x : B.Z 0) : ∃ c : k, x.val = c • B.unit
  first : Subsingleton (B.H 1)

namespace Seed

def part : ∀ i, Submodule k (B.obj i)
  | 0 => Submodule.span k {B.unit}
  | _+1 => ⊥

lemma unit_mem : B.unit ∈ part B 0 :=
  Submodule.subset_span (Set.mem_singleton _)

lemma constants (x : part B 0) : ∃ c : k, x.val = c • B.unit := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show x.val ∈ Submodule.span k {B.unit} from x.property)
  exact ⟨c,hc.symm⟩

lemma trivial (h : 0 < i) (x : part B i) : x.val = 0 := by
  cases i with
  | zero => omega
  | succ i => exact x.property

lemma closed (x : part B i) : B.d i x.val = 0 := by
  cases i with
  | zero =>
    obtain ⟨c,hc⟩ := constants B x
    rw [hc,map_smul,B.closed,smul_zero]
  | succ i => rw [trivial B (by omega),map_zero]

lemma mul_mem (e : i+j=l) (x : part B i) (y : part B j) :
    B.mul i j l e x.val y.val ∈ part B l := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : l = j := by omega
    subst this
    obtain ⟨c,hc⟩ := constants B x
    rw [hc,LinearMap.map_smul₂,B.one_mul]
    exact Submodule.smul_mem _ c y.property
  rw [trivial B hi,LinearMap.map_zero₂]
  exact Submodule.zero_mem _

def mul (i j l : ℕ) (e : i+j=l) : part B i →ₗ[k] part B j →ₗ[k] part B l :=
  LinearMap.mk₂ k (fun x y => ⟨_,mul_mem B e x y⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

end Seed

def seed : DGA k where
  obj n := ModuleCat.of k (Seed.part B n)
  d _ := 0
  dd _ _ := rfl
  unit := ⟨B.unit,Seed.unit_mem B⟩
  closed := rfl
  mul := Seed.mul B
  one_mul i x := Subtype.ext (B.one_mul _ x.val)
  mul_one i x := Subtype.ext (B.mul_one _ x.val)
  comm i j x y := Subtype.ext (B.comm _ _ x.val y.val)
  assoc i j l x y z := Subtype.ext (B.assoc _ _ _ x.val y.val z.val)
  leibniz i j x y := by
    rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.map_zero₂,
      map_zero,smul_zero,add_zero]

def seedMap : B.seed.Hom B where
  map i := (Seed.part B i).subtype
  map_d _ x := (Seed.closed B x).symm
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

theorem seed_reduced : B.seed.Reduced where
  degreeZero x := by
    obtain ⟨c,hc⟩ := Seed.constants B x
    exact ⟨c,Subtype.ext hc⟩
  degreeOne x := Subtype.ext (Seed.trivial B (by omega) x)

theorem seed_pos (hi : 0 < i) (x : B.seed.obj i) : x = 0 :=
  Subtype.ext (Seed.trivial B hi x)

theorem seed_trivial (hi : 0 < i) : Subsingleton (B.seed.H i) := by
  have he (x : B.seed.H i) : x = 0 := by
    obtain ⟨z,rfl⟩ := B.seed.onto i x
    have hz : z = 0 := Subtype.ext (B.seed_pos hi z.val)
    rw [hz,map_zero]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem seed_through (h : B.SimplyConnected) : B.seedMap.Through 1 := by
  have ht (i : ℕ) (hi : 0 < i) : Function.Injective (B.seedMap.mapH i) :=
    fun x y _ => (B.seed_trivial hi).allEq x y
  refine ⟨?_,ht _ (by omega)⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · refine ⟨B.seedMap.mapH_inj (Submodule.subtype_injective _) (by intros; omega),?_⟩
    intro x
    obtain ⟨z,rfl⟩ := B.onto 0 x
    obtain ⟨c,hc⟩ := h.constants z
    have hz : z.val ∈ Seed.part B 0 := hc.symm ▸ Submodule.smul_mem _ c (Seed.unit_mem B)
    exact ⟨B.seed.toH 0 ⟨⟨z.val,hz⟩,rfl⟩,rfl⟩
  · exact ⟨ht _ (by omega),fun y => ⟨0,h.first.allEq _ y⟩⟩

end Monodromy.PL.DGA
