module

public import ArbitraryMonodromy.FilteredMVConnect
public import ArbitraryMonodromy.DescendSmall
public import ArbitraryMonodromy.DescendSections

@[expose] public section

/-! Naturality for maps of open covers. For two contractible opens the
connecting homomorphism gives the natural suspension isomorphism. -/

noncomputable section
namespace Monodromy.Singular.MV
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {n : ℕ}

theorem excision (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] : Excision k X := by
  intro U V hu hv cover n x hx hs
  obtain ⟨y,hy,he⟩ := small_exact hu hv cover x hx ((small_iff U V x).mp hs)
  exact ⟨y,hy,(small_iff U V y).mpr he⟩

theorem acyclic (k : Type u) [Field k] (hu : IsOpen U) (hv : IsOpen V)
    (cover : U ∪ V = Set.univ) : Acyclic k U V :=
  excision k X hu hv cover

theorem restrict_zero_injective (k : Type u) [Field k] (cover : U ∪ V = Set.univ) :
    Function.Injective (restrictH k U V 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,hx,rfl⟩ := rep a
  rw [← clPair_ρ _ _ hx] at ha
  have he : ρ U V x = 0 := Prod.ext (cl_zero_deg (congrArg Prod.fst ha))
    (cl_zero_deg (congrArg Prod.snd ha))
  have hz : x = 0 := by
    funext σ
    apply (small_iff U V _).mp he
    have h : σ (first 0) ∈ U ∪ V := cover.symm ▸ Set.mem_univ _
    have hs (p) : σ p = σ (first 0) := congrArg σ ((inferInstance : Subsingleton (Convexity.StdSimplex ℝ (Fin 1))).elim _ _)
    rcases h with hu|hv
    · exact .inl (by rintro _ ⟨p,rfl⟩; rw [hs]; exact hu)
    · exact .inr (by rintro _ ⟨p,rfl⟩; rw [hs]; exact hv)
  subst x
  rfl

section Natural

variable {S T : Set Y} (f : ContinuousMap Y X)
    (hu : Set.MapsTo f S U) (hv : Set.MapsTo f T V)

def pull : both k U V n →ₗ[k] both k S T n :=
  (res (into f hu)).prodMap (res (into f hv))

lemma pull_d (y : both k U V n) : pull f hu hv (dPair y) = dPair (pull f hu hv y) :=
  Prod.ext (res_d _ _) (res_d _ _)

lemma pull_Δ (y : both k U V n) :
    res (interMap f hu hv) (Δ y) = Δ (pull f hu hv y) := rfl

lemma pull_ρ (x : co k X n) : pull f hu hv (ρ U V x) = ρ S T (res f x) := rfl

lemma connecting_natural (h : Acyclic k U V) (h' : Acyclic k S T)
    (a : H k (U ∩ V : Set X) n) :
    connecting h' n (mapH k (interMap f hu hv) n a) = mapH k f (n+1) (connecting h n a) := by
  obtain ⟨y,x,hy,hx,he,ha,hb⟩ := connects h a
  rw [← hb,← ha]
  exact connecting_eq h' ⟨pull f hu hv y,res f x,
    by rw [← pull_Δ,← res_d,hy,map_zero],by rw [← res_d,hx,map_zero],
    by rw [← pull_d,he,pull_ρ],rfl,rfl⟩

end Natural

open Fib

lemma map_one (f : ContinuousMap Y X) : mapH k f 0 (oneH k X) = oneH k Y := rfl

lemma connected_scalar [PathConnectedSpace X] (a : H k X 0) :
    ∃ c : k, c • oneH k X = a := by
  let L := constant X (ModuleCat.of k k)
  obtain ⟨u,rfl⟩ := (sectionsEquiv L).surjective a
  let b := Classical.arbitrary X
  let s : sections L := scalarUnit k X
  let c : k := u.val ⟨b⟩
  refine ⟨c,(map_smul (sectionsEquiv L) c s).symm.trans ?_⟩
  apply congrArg (sectionsEquiv L)
  apply Subtype.ext
  funext x
  exact (mul_one c).trans (u.property (path b x).hom)

section Suspension
variable [ContractibleSpace U] [ContractibleSpace V]

lemma pair_zero (y : pairH k U V (n+1)) : y = 0 :=
  Prod.ext (Contractible.positive y.1) (Contractible.positive y.2)

lemma onto_connecting (h : Acyclic k U V) (n : ℕ) : Function.Surjective (connecting h n) :=
  fun a => (exact_connecting h n a).mp (pair_zero _)

lemma inj_connecting (h : Acyclic k U V) (n : ℕ) :
    Function.Injective (connecting h (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := (exact_difference h _ a).mp ha
  rw [pair_zero b,map_zero]

def shift (h : Acyclic k U V) (n : ℕ) : H k (U ∩ V : Set X) (n+1) ≃ₗ[k] H k X (n+2) :=
  LinearEquiv.ofBijective (connecting h (n+1)) ⟨inj_connecting h n,onto_connecting h (n+1)⟩

lemma connecting_zero (h : Acyclic k U V) (a : H k (U ∩ V : Set X) 0) :
    connecting h 0 a = 0 ↔ ∃ c : k, c • oneH k (U ∩ V : Set X) = a := by
  rw [exact_difference h _ a]
  constructor
  · rintro ⟨⟨b,c⟩,rfl⟩
    obtain ⟨s,rfl⟩ := Contractible.scalar b
    obtain ⟨t,rfl⟩ := Contractible.scalar c
    exact ⟨s-t,by rw [difference_apply]; dsimp; rw [map_smul,map_smul,map_one,map_one,sub_smul]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨(c • oneH k U,0),by rw [difference_apply]; dsimp; rw [map_smul,map_one,map_zero,sub_zero]⟩

def suspensionEquiv (h : Acyclic k U V)
    (E : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Y) (n : ℕ) :
    H k Y (n+1) ≃ₗ[k] H k X (n+2) :=
  (homotopyEquiv (ModuleCat.of k k) E (n+1)).trans (shift h n)

theorem suspension_natural (h : Acyclic k U V)
    (E : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Y) (n : ℕ)
    (f : ContinuousMap X X) (g : ContinuousMap Y Y)
    (hu : Set.MapsTo f U U) (hv : Set.MapsTo f V V)
    (comm : (E.toFun.comp (interMap f hu hv)).Homotopic (g.comp E.toFun))
    (a : H k Y (n+1)) :
    suspensionEquiv h E n (mapH k g (n+1) a) = mapH k f (n+2) (suspensionEquiv h E n a) := by
  have he := induce_homotopic (ModuleCat.of k k) comm (n+1)
  rw [induce_comp,induce_comp] at he
  refine Eq.trans ?_ (connecting_natural f hu hv h h (mapH k E.toFun (n+1) a))
  exact congrArg (connecting h (n+1)) (DFunLike.congr_fun he.symm a)

theorem suspension_one [PathConnectedSpace Y] (h : Acyclic k U V)
    (E : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Y) : Subsingleton (H k X 1) := by
  suffices ∀ x : H k X 1, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨a,rfl⟩ := onto_connecting h 0 x
  obtain ⟨b,rfl⟩ := (homotopyEquiv (ModuleCat.of k k) E 0).surjective a
  obtain ⟨c,rfl⟩ := connected_scalar b
  refine (connecting_zero h _).mpr ⟨c,?_⟩
  rw [map_smul]
  rfl

end Suspension
end Monodromy.Singular.MV
