module

public import ArbitraryMonodromy.RegularFunctions
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! The Zariski topology on a set of points with a specified algebra
of regular functions. Principal opens are a basis. -/

namespace Monodromy.Zariski
variable {k G : Type*} [Field k] (R : Subalgebra k (G → k))

@[instance_reducible] def space : TopologicalSpace G where
  IsOpen U := ∀ g ∈ U, ∃ f ∈ R, f g ≠ 0 ∧ ∀ h, f h ≠ 0 → h ∈ U
  isOpen_univ := fun _ _ => ⟨1,R.one_mem,one_ne_zero,fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV g hg
    obtain ⟨f,hf,ne,u⟩ := hU g hg.1
    obtain ⟨a,ha,ne',v⟩ := hV g hg.2
    exact ⟨f*a,R.mul_mem hf ha,mul_ne_zero ne ne',fun h hh =>
      ⟨u h (left_ne_zero_of_mul hh), v h (right_ne_zero_of_mul hh)⟩⟩
  isOpen_sUnion := by
    rintro S hS g ⟨U,hu,hg⟩
    obtain ⟨f,hf,ne,h⟩ := hS U hu g hg
    exact ⟨f,hf,ne,fun a ha => ⟨U,hu,h a ha⟩⟩

def component (x : G) : Set G := @connectedComponent G (space R) x

lemma self (x : G) : x ∈ component R x := @mem_connectedComponent G (space R) x

lemma basic {f : G → k} (hf : f ∈ R) : @IsOpen G (space R) {g | f g ≠ 0} :=
  fun _ h => ⟨f,hf,h,fun _ h => h⟩

lemma zero {f : G → k} (hf : f ∈ R) : @IsClosed G (space R) {g | f g = 0} :=
  by
    let := space R
    exact ⟨basic R hf⟩

lemma restrict {f : G → k} (hf : f ∈ R) (a : k) :
    @IsOpen G (space R) {g | f g ≠ a} := by
  let := space R
  have h := basic R (R.sub_mem hf (R.algebraMap_mem a))
  change IsOpen {g | f g - a ≠ 0} at h
  simpa only [sub_ne_zero] using h

lemma finite_on_component {f : G → k} (hf : f ∈ R) {x : G}
    (hfin : (f '' component R x).Finite) {g : G} (hg : g ∈ component R x) :
    f g = f x := by
  classical
  let := space R
  let S := hfin.toFinset.erase (f x)
  let U := ⋂ a ∈ S, {t | f t ≠ a}
  let W := {t | f t ≠ f x}
  have hu : IsOpen U := isOpen_biInter_finset fun a _ => restrict R hf a
  have hw : IsOpen W := restrict R hf _
  have hx : x ∈ U := by
    simp only [U,Set.mem_iInter,Set.mem_ofPred]
    exact fun a ha => (Finset.mem_erase.mp ha).1.symm
  have hs : ∀ t ∈ component R x, t ∈ U ↔ f t = f x := by
    intro t ht
    simp only [U,Set.mem_iInter,Set.mem_ofPred]
    constructor
    · intro he
      by_contra hn
      exact he (f t) (Finset.mem_erase.mpr ⟨hn,hfin.mem_toFinset.mpr ⟨t,ht,rfl⟩⟩) rfl
    · exact fun he a ha => he ▸ (Finset.mem_erase.mp ha).1.symm
  by_contra hne
  have cov : component R x ⊆ U ∪ W := fun t ht =>
    (eq_or_ne (f t) (f x)).imp (hs t ht).mpr id
  have pc : IsPreconnected (component R x) := isPreconnected_connectedComponent
  obtain ⟨t,ht,hu',hw'⟩ := pc U W hu hw cov ⟨x,self R x,hx⟩ ⟨g,hg,hne⟩
  exact hw' ((hs t ht).mp hu')

/-- When f/g has finite range, its zero locus in the principal open g ≠ 0
is also open in the ambient space. -/
lemma ratio_open {f g : G → k} (hf : f ∈ R) (hg : g ∈ R)
    (fin : (Set.range (f/g)).Finite) :
    @IsOpen G (space R) {t | g t ≠ 0 ∧ f t = 0} := by
  classical
  let := space R
  let S := fin.toFinset.erase 0
  have hu (a : k) : IsOpen {t | f t ≠ a * g t} := by
    have h := basic R (R.sub_mem hf (R.mul_mem (R.algebraMap_mem a) hg))
    change IsOpen {t | f t - a * g t ≠ 0} at h
    simpa only [sub_ne_zero] using h
  have he : {t | g t ≠ 0 ∧ f t = 0} =
      {t | g t ≠ 0} ∩ ⋂ a ∈ S, {t | f t ≠ a * g t} := by
    ext t
    simp only [Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter]
    refine and_congr_right fun h => ⟨fun e a ha => ?_,fun u => ?_⟩
    · rw [e]
      exact (mul_ne_zero (Finset.mem_erase.mp ha).1 h).symm
    · by_contra hne
      have ha : f t / g t ∈ S := Finset.mem_erase.mpr
        ⟨div_ne_zero hne h,fin.mem_toFinset.mpr ⟨t,rfl⟩⟩
      exact u _ ha (div_mul_cancel₀ _ h).symm
  rw [he]
  exact (basic R hg).inter (isOpen_biInter_finset fun a _ => hu a)

end Monodromy.Zariski
