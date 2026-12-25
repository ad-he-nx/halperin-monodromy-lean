module

public import ArbitraryMonodromy.FilteredSuspension

@[expose] public section

/-! A path-class assignment parallel on a two-set open cover is parallel globally. -/

noncomputable section
namespace Monodromy.Singular
namespace TwoOpen
open CategoryTheory Topology
open scoped unitInterval
universe v
variable {X : Type v} [TopologicalSpace X] {U V : Set X} {o x y z : X}

abbrev Hom (a b : X) := FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b

def arr (p : Path x y) : Hom x y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

lemma comp (p : Path x y) (q : Path y z) : arr (p.trans q) = arr p ≫ arr q := rfl

variable (s : ∀ a : X, Hom o a)

/-- Parallel along all paths in an open piece. -/
def On (U : Set X) : Prop :=
  ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → s a ≫ arr p = s b

def Can (f : C(ℝ,X)) (a b : ℝ) : Prop :=
  ∀ p : Path a b, s (f a) ≫ arr (p.map f.continuous) = s (f b)

lemma within (f : C(ℝ,X)) {a b : ℝ} (p : JoinedIn (f ⁻¹' U) a b) (hu : On s U) :
    Can s f a b := by
  intro q
  have he : arr (q.map f.continuous) = arr (p.somePath.map f.continuous) :=
    Quotient.sound ((SimplyConnectedSpace.paths_homotopic q p.somePath).map f)
  rw [he]
  exact hu _ p.somePath_mem

lemma near (f : C(ℝ,X)) {a : ℝ} (hu : On s U) (op : IsOpen U) (ha : f a ∈ U) :
    ∀ᶠ b in 𝓝 a, Can s f a b ∧ Can s f b a := by
  filter_upwards [pathComponentIn_mem_nhds ((op.preimage f.continuous).mem_nhds ha)] with b hb
  have h : JoinedIn (f ⁻¹' U) a b := hb
  exact ⟨within s f h hu,within s f h.symm hu⟩

lemma all (hu : On s U) (hv : On s V) (ou : IsOpen U) (ov : IsOpen V)
    (cov : U ∪ V = Set.univ) (f : C(ℝ,X)) (a b : ℝ) : Can s f a b := by
  apply PreconnectedSpace.induction₂'
  · intro t
    have ht : f t ∈ U ∪ V := cov.symm ▸ Set.mem_univ _
    exact ht.elim (near s f hu ou) (near s f hv ov)
  · constructor
    intro i j k hij hjk q
    let p := PathConnectedSpace.somePath i j
    let r := PathConnectedSpace.somePath j k
    have he : arr (q.map f.continuous) = arr ((p.trans r).map f.continuous) :=
      Quotient.sound ((SimplyConnectedSpace.paths_homotopic q (p.trans r)).map f)
    rw [he,Path.map_trans,comp,← Category.assoc,hij p,hjk r]

lemma via (f : C(ℝ,X)) {a b : ℝ} (h : Can s f a b) (p : Path a b) (q : Path x y)
    (e : ∀ t, f (p t) = q t) : s x ≫ arr q = s y := by
  have ex : f a = x := by simpa using e 0
  have ey : f b = y := by simpa using e 1
  subst x y
  have eq : p.map f.continuous = q := by ext t; exact e t
  rw [← eq]
  exact h p

theorem simple [PathConnectedSpace X] (hu : On s U) (hv : On s V)
    (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = Set.univ) :
    SimplyConnectedSpace X := by
  refine (simply_connected_iff_paths_homotopic' (Y := X)).mpr ⟨inferInstance,?_⟩
  have eq {a b : X} (p : Path a b) : s a ≫ arr p = s b :=
    via s p.extend (all s hu hv ou ov cov p.extend 0 1)
      (show Path (0:ℝ) 1 from ⟨⟨Subtype.val,continuous_subtypeVal⟩,rfl,rfl⟩)
      p (fun t => p.extend_apply t.property)
  intro x y p q
  apply Path.Homotopic.Quotient.eq.mp
  exact (cancel_epi (s x)).mp ((eq p).trans (eq q).symm)

end TwoOpen

end Monodromy.Singular
