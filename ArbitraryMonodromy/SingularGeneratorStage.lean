module

public import ArbitraryMonodromy.SingularGeneratorSeed
public import ArbitraryMonodromy.DescendIndecomposables

@[expose] public section

/-! Iterating the free generating step. The stage indexed by n has
generators of degrees 2 through n+1. Its differential is decomposable
and the comparison is correct on cohomology through n+1. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B : DGA k} {i j l n : ℕ}

def Generated (A : DGA k) (n : ℕ) : Prop :=
  ∀ i, n < i → ∀ x : A.obj i, x ∈ A.decomposable i

lemma Hom.map_decomposable (f : A.Hom B) {x : A.obj i} (h : x ∈ A.decomposable i) :
    f.map i x ∈ B.decomposable i := by
  suffices A.decomposable i ≤ (B.decomposable i).comap (f.map i) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,e,hp,hq,a,b,rfl⟩
  exact Submodule.subset_span ⟨p,q,e,hp,hq,_,_,(f.map_mul p q i e a b).symm⟩

namespace Generators
variable (G : Generators A n)

theorem generated (h : A.Reduced) (hn : 1 < n) (ha : A.Generated (n-1)) :
    G.adjoin.Generated n := by
  intro i hi x
  induction i,x using G.induction with
  | base i a => exact G.incl.map_decomposable (ha i (by omega) a)
  | gen v => omega
  | add i x y hx hy => exact Submodule.add_mem _ (hx hi) (hy hi)
  | smul i c x hx => exact Submodule.smul_mem _ c (hx hi)
  | mul i j l e x y hx hy =>
    rcases Nat.eq_zero_or_pos i with rfl | ip
    · have hlj : l = j := by omega
      subst hlj
      obtain ⟨c,rfl⟩ := (G.reduced h hn).degreeZero x
      rw [LinearMap.map_smul₂,G.adjoin.one_mul]
      exact Submodule.smul_mem _ _ (hy hi)
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · have hli : l = i := by omega
      subst hli
      obtain ⟨c,rfl⟩ := (G.reduced h hn).degreeZero y
      rw [map_smul,G.adjoin.mul_one]
      exact Submodule.smul_mem _ _ (hx hi)
    exact Submodule.subset_span ⟨i,j,e,ip,jp,x,y,rfl⟩

theorem minimal (h : A.Reduced) (hn : 1 < n) (ha : A.Generated (n-1))
    (hm : A.MinimalDifferential) : G.adjoin.MinimalDifferential where
  degree_one := ⟨fun x y =>
    ((G.reduced h hn).degreeOne x).trans ((G.reduced h hn).degreeOne y).symm⟩
  decomposes i hi x := by
    by_cases hlt : i < n
    · obtain ⟨a,rfl⟩ := G.below h hn hlt x
      rw [← G.incl.map_d]
      exact G.incl.map_decomposable (hm.decomposes _ hi a)
    exact G.generated h hn ha _ (by omega) _

end Generators

namespace Minimal
variable (B : DGA k)

structure Stage where
  algebra : DGA k
  comparison : algebra.Hom B

def stage : ℕ → Stage B
  | 0 => ⟨B.seed,B.seedMap⟩
  | n+1 => ⟨(stage n).comparison.algebra (n+2), (stage n).comparison.extend (n+2)⟩

abbrev model (n : ℕ) : DGA k := (stage B n).algebra

abbrev compare (n : ℕ) : (model B n).Hom B := (stage B n).comparison

abbrev generators (n : ℕ) := (compare B n).gens (n+2)

def edge (n : ℕ) : (model B n).Hom (model B (n+1)) := (generators B n).incl

theorem reduced (n : ℕ) : (model B n).Reduced := by
  induction n with
  | zero => exact B.seed_reduced
  | succ n ih => exact (generators B n).reduced ih (by omega)

theorem generated (n : ℕ) : (model B n).Generated (n+1) := by
  induction n with
  | zero =>
    intro i hi x
    have e : x = 0 := B.seed_pos (by omega) x
    rw [e]
    exact Submodule.zero_mem _
  | succ n ih => exact (generators B n).generated (reduced B n) (by omega) ih

theorem minimal (n : ℕ) : (model B n).MinimalDifferential := by
  induction n with
  | zero =>
    refine ⟨⟨fun x y => (B.seed_reduced.degreeOne x).trans (B.seed_reduced.degreeOne y).symm⟩,?_⟩
    intro i hi x
    change (0 : B.seed.obj (i+1)) ∈ B.seed.decomposable (i+1)
    exact Submodule.zero_mem _
  | succ n ih => exact (generators B n).minimal (reduced B n) (by omega) (generated B n) ih

theorem through (h : B.SimplyConnected) (n : ℕ) : (compare B n).Through (n+1) := by
  induction n with
  | zero => exact B.seed_through h
  | succ n ih => exact (compare B n).improve (reduced B n) (by omega) ih

lemma edge_inj (n i : ℕ) : Function.Injective ((edge B n).map i) :=
  (generators B n).incl_injective _

lemma edge_bij (hi : i ≤ n+1) : Function.Bijective ((edge B n).map i) :=
  ⟨edge_inj B n i,(generators B n).below (reduced B n) (by omega) (by omega)⟩

lemma compare_edge (n i : ℕ) (x : (model B n).obj i) :
    (compare B (n+1)).map i ((edge B n).map i x) = (compare B n).map i x := rfl

end Minimal
end Monodromy.PL.DGA
