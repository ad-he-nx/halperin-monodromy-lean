module

public import ArbitraryMonodromy.CochainData

@[expose] public section

/-! Local cohomology in natural degrees as cycles modulo coboundaries.
Functoriality, additivity, the class of a section and its naturality are
all deduced from the cochain data. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


def cycles (n : ℕ) (L : System k X) := LinearMap.ker (D.d n L)

def incoming (n : ℕ) (L : System k X) :
    (D.C n).obj L →ₗ[k] D.cycles (n+1) L :=
  (D.d n L).codRestrict _ (D.dd n L)

def boundaries : ∀ (n : ℕ) (L : System k X), Submodule k (D.cycles n L)
  | 0, _ => ⊥
  | n+1, L => LinearMap.range (D.incoming n L)

abbrev Group (n : ℕ) (L : System k X) :=
  D.cycles n L ⧸ D.boundaries n L

def toH (n : ℕ) (L : System k X) : D.cycles n L →ₗ[k] D.Group n L :=
  (D.boundaries n L).mkQ

theorem onto (n : ℕ) (L : System k X) : Function.Surjective (D.toH n L) :=
  (D.boundaries n L).mkQ_surjective

theorem kernel (n : ℕ) (L : System k X) : LinearMap.ker (D.toH n L) = D.boundaries n L :=
  (D.boundaries n L).ker_mkQ

theorem zero_iff {n : ℕ} (x : D.cycles (n+1) L) :
    D.toH (n+1) L x = 0 ↔ ∃ z, D.d n L z = x.val := by
  rw [← LinearMap.mem_ker, D.kernel, boundaries, LinearMap.mem_range]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem zero_injective (L : System k X) : Function.Injective (D.toH 0 L) :=
  LinearMap.ker_eq_bot.mp (by rw [D.kernel,boundaries])

/-- Degree zero has no incoming differential. -/
def zeroEquiv (L : System k X) : D.cycles 0 L ≃ₗ[k] D.Group 0 L :=
  LinearEquiv.ofBijective _ ⟨D.zero_injective L,D.onto 0 L⟩

def cycleMap (n : ℕ) (f : L ⟶ M) : D.cycles n L →ₗ[k] D.cycles n M :=
  (((D.C n).map f).hom.comp (D.cycles n L).subtype).codRestrict _ (by
    intro x
    change D.d n M (((D.C n).map f).hom x.val) = 0
    rw [D.d_natural,show D.d n L x.val = 0 from x.property,map_zero])

lemma cycleMap_val (n : ℕ) (f : L ⟶ M) (x : D.cycles n L) :
    (D.cycleMap n f x).val = ((D.C n).map f).hom x.val := rfl

lemma sends_boundary (n : ℕ) (f : L ⟶ M) :
    D.boundaries n L ≤ (D.boundaries n M).comap (D.cycleMap n f) := by
  cases n with
  | zero => rw [boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨((D.C n).map f).hom z,Subtype.ext (D.d_natural n f z)⟩

def change (n : ℕ) (f : L ⟶ M) : D.Group n L →ₗ[k] D.Group n M :=
  (D.boundaries n L).mapQ (D.boundaries n M) (D.cycleMap n f) (D.sends_boundary n f)

lemma change_toH (n : ℕ) (f : L ⟶ M) (x : D.cycles n L) :
    D.change n f (D.toH n L x) = D.toH n M (D.cycleMap n f x) := rfl

lemma change_id (n : ℕ) (L : System k X) : D.change n (𝟙 L) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := D.onto n L z
  rw [D.change_toH,LinearMap.id_apply]
  apply congrArg (D.toH n L)
  exact Subtype.ext (by rw [D.cycleMap_val,CategoryTheory.Functor.map_id,ModuleCat.hom_id]; rfl)

lemma change_comp (n : ℕ) (f : L ⟶ M) (g : M ⟶ N) :
    D.change n (f ≫ g) = (D.change n g).comp (D.change n f) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := D.onto n L z
  rw [LinearMap.comp_apply,D.change_toH,D.change_toH,D.change_toH]
  apply congrArg (D.toH n N)
  exact Subtype.ext (by simp only [D.cycleMap_val,Functor.map_comp,ModuleCat.hom_comp,
    LinearMap.comp_apply])

lemma change_add (n : ℕ) (f g : L ⟶ M) :
    D.change n (f+g) = D.change n f + D.change n g := by
  have := D.additive n
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := D.onto n L z
  rw [LinearMap.add_apply,D.change_toH,D.change_toH,D.change_toH,← map_add]
  apply congrArg (D.toH n M)
  exact Subtype.ext (by simp only [D.cycleMap_val,Functor.map_add,ModuleCat.hom_add,
    LinearMap.add_apply,Submodule.coe_add])

def natH (n : ℕ) : System k X ⥤ ModuleCat.{w} k where
  obj L := ModuleCat.of k (D.Group n L)
  map f := ModuleCat.ofHom (D.change n f)
  map_id L := ModuleCat.hom_ext (D.change_id n L)
  map_comp f g := ModuleCat.hom_ext (D.change_comp n f g)

instance natH_additive (n : ℕ) : (D.natH n).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (D.change_add n f g)

def sectionCycle (u : Global L) : D.cycles 0 L :=
  ⟨_,D.section_closed u⟩

def sectionClass (u : Global L) : D.Group 0 L := D.toH 0 L (D.sectionCycle u)

lemma section_natural (f : L ⟶ M) (u : Global L) :
    D.sectionClass (Global.map f u) = D.change 0 f (D.sectionClass u) :=
  congrArg (D.toH 0 M) (show D.sectionCycle (Global.map f u) =
    D.cycleMap 0 f (D.sectionCycle u) from Subtype.ext (D.natural f u))

end Monodromy.LocalSystems.CochainData
