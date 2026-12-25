module

public import ArbitraryMonodromy.SingularGeneratorChoice

@[expose] public section

/-! The generating step. The free extension corrects the cohomology in
degree n, makes the map injective in degree n+1 and leaves the lower
cohomology unchanged. The proof works also for infinitely many generators. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B : DGA k} {n i : ℕ}

namespace Hom
variable (f : A.Hom B)

lemma mapH_surj (s : Function.Surjective (f.map i)) (inj : Function.Injective (f.map (i+1))) :
    Function.Surjective (f.mapH i) := by
  intro x
  obtain ⟨z,rfl⟩ := B.onto i x
  obtain ⟨a,ha⟩ := s z.val
  have he : A.d i a = 0 := by
    apply inj
    rw [f.map_d,ha,B.closed_of_mem,map_zero]
  exact ⟨A.toH i ⟨a,he⟩,congrArg (B.toH i) (Subtype.ext ha)⟩

lemma mapH_inj (inj : Function.Injective (f.map i))
    (s : ∀ j, j+1=i → Function.Surjective (f.map j)) :
    Function.Injective (f.mapH i) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨z,rfl⟩ := A.onto i x
  rw [f.mapH_toH] at hx
  cases i with
  | zero =>
    have he := B.zero_injective (hx.trans (map_zero (B.toH 0)).symm)
    have hz : z = 0 := Subtype.ext (inj
      ((congrArg Subtype.val he).trans (map_zero (f.map 0)).symm))
    rw [hz,map_zero]
  | succ i =>
    obtain ⟨w,hw⟩ := (B.zero_iff _).mp hx
    obtain ⟨a,rfl⟩ := s i rfl w
    exact (A.zero_iff _).mpr ⟨a,inj ((f.map_d _ _).trans hw)⟩

lemma old_below (h : A.Reduced) (hn : 1 < n) (hi : i < n) :
    Function.Bijective ((f.includeOld n).mapH i) :=
  ⟨(f.includeOld n).mapH_inj ((f.gens n).incl_injective _) (fun _ _ =>
      (f.gens n).below h hn (by omega)),
    (f.includeOld n).mapH_surj ((f.gens n).below h hn hi) ((f.gens n).incl_injective _)⟩

lemma extend_below (h : A.Reduced) (hn : 1 < n) (hi : i < n)
    (b : Function.Bijective (f.mapH i)) :
    Function.Bijective ((f.extend n).mapH i) := by
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := (f.old_below h hn hi).2 x
    obtain ⟨y,rfl⟩ := (f.old_below h hn hi).2 y
    rw [extend_old_H,extend_old_H] at he
    exact congrArg _ (b.1 he)
  · intro x
    obtain ⟨y,rfl⟩ := b.2 x
    exact ⟨_,f.extend_old_H n y⟩

def generatorZ (n : ℕ) (v : f.addSpace n) : (f.algebra n).Z n :=
  ⟨f.newGen n (v,0),by
    change (f.algebra n).d n _ = 0
    rw [newGen_d,map_zero,Submodule.coe_zero,map_zero]⟩

def generatorH (n : ℕ) (v : f.addSpace n) : (f.algebra n).H n :=
  (f.algebra n).toH n (f.generatorZ n v)

lemma generatorH_zero (n : ℕ) : f.generatorH n 0 = 0 := by
  have e : f.generatorZ n 0 = 0 := Subtype.ext (map_zero (f.newGen n))
  rw [generatorH,e,map_zero]

lemma extend_generatorH (v : f.addSpace n) :
    (f.extend n).mapH n (f.generatorH n v) = v.val := by
  rw [generatorH,mapH_toH]
  have e : (f.extend n).mapZ n (f.generatorZ n v) = B.representatives n v.val := by
    apply Subtype.ext
    change (f.extend n).map n (f.newGen n (v,0)) = _
    rw [extend_gen,map_zero,add_zero]
  rw [e,toH_representatives]

lemma split_closed (h : A.Reduced) (hn : 1 < n) (z : (f.algebra n).Z n) :
    ∃ (a : A.Z n) (v : f.addSpace n),
      (f.includeOld n).mapZ n a + f.generatorZ n v = z := by
  obtain ⟨a,v,w,e⟩ := f.at_degree h hn z.val
  have hc := (f.algebra n).closed_of_mem z
  rw [← e,map_add,← (f.includeOld n).map_d,newGen_d,← map_add] at hc
  have he := (f.gens n).incl_injective _ (hc.trans (map_zero ((f.includeOld n).map _)).symm)
  have hw : w = 0 := by
    apply Subtype.ext
    change w.val = 0
    rw [← f.rel_class,A.zero_iff]
    exact ⟨-a,by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right he)⟩
  subst w
  rw [map_zero,Submodule.coe_zero,add_zero] at he
  exact ⟨⟨a,he⟩,v,Subtype.ext e⟩

lemma split_class (h : A.Reduced) (hn : 1 < n) (x : (f.algebra n).H n) :
    ∃ a v, (f.includeOld n).mapH n a + f.generatorH n v = x := by
  obtain ⟨z,rfl⟩ := (f.algebra n).onto n x
  obtain ⟨a,v,rfl⟩ := f.split_closed h hn z
  exact ⟨A.toH n a,v,(map_add ((f.algebra n).toH n) _ _).symm⟩

theorem extend_surj (n : ℕ) : Function.Surjective ((f.extend n).mapH n) := by
  intro y
  have hy : y ∈ LinearMap.range (f.mapH n) ⊔ f.addSpace n := by
    rw [(f.add_compl n).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_,⟨x,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  exact ⟨(f.includeOld n).mapH n x + f.generatorH n ⟨v,hv⟩,by
    rw [map_add,extend_old_H,extend_generatorH]⟩

theorem extend_inj (h : A.Reduced) (hn : 1 < n) (b : Function.Injective (f.mapH n)) :
    Function.Injective ((f.extend n).mapH n) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,v,rfl⟩ := f.split_class h hn x
  rw [map_add,extend_old_H,extend_generatorH] at hx
  have hv : v = 0 := by
    apply Subtype.ext
    apply Submodule.disjoint_def.mp (f.add_compl n).disjoint _ _ v.property
    exact ⟨-a,by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hx⟩
  subst v
  rw [Submodule.coe_zero,add_zero] at hx
  have ha := b (hx.trans (map_zero _).symm)
  rw [ha,map_zero,generatorH_zero,add_zero]

theorem extend_next (h : A.Reduced) (hn : 1 < n) :
    Function.Injective ((f.extend n).mapH (n+1)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (f.includeOld n).mapH_surj ((f.gens n).above h hn)
    ((f.gens n).incl_injective _) x
  rw [extend_old_H] at hx
  let w : f.killSpace n := ⟨a,hx⟩
  change (f.includeOld n).mapH (n+1) w.val = 0
  rw [← f.rel_class,mapH_toH,(f.algebra n).zero_iff]
  exact ⟨_,f.newGen_d 0 w⟩

/-- An n-stage comparison induces isomorphisms through n and is injective
in degree n+1. -/
def Through (n : ℕ) : Prop :=
  (∀ i ≤ n, Function.Bijective (f.mapH i)) ∧ Function.Injective (f.mapH (n+1))

theorem improve (h : A.Reduced) (hn : 1 ≤ n) (b : f.Through n) :
    (f.extend (n+1)).Through (n+1) := by
  refine ⟨?_,f.extend_next h (by omega)⟩
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨f.extend_inj h (by omega) b.2,f.extend_surj _⟩
  exact f.extend_below h (by omega) lt (b.1 i (by omega))

end Hom
end Monodromy.PL.DGA
