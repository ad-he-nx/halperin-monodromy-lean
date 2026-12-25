module

public import ArbitraryMonodromy.SingularGeneratorModel

@[expose] public section

/-! Identification of the indecomposables with the generators adjoined
in each degree. No basis is chosen, and no finite type hypothesis is
needed. The old algebra contains every product of two positive factors
in the new degree, while a nonzero new generator cannot be old. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B : DGA k} {i j l n : ℕ}

namespace Hom
variable (f : A.Hom B)

lemma contains_products (n : ℕ) (s : ∀ i < n, Function.Surjective (f.map i)) :
    B.decomposable n ≤ LinearMap.range (f.map n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  obtain ⟨a,rfl⟩ := s i (by omega) x
  obtain ⟨b,rfl⟩ := s j (by omega) y
  exact ⟨_,f.map_mul i j n e a b⟩

lemma newGen_not_old (v : f.addSpace n) (w : f.killSpace n) (a : A.obj n)
    (e : f.newGen n (v,w) = (f.includeOld n).map n a) : v = 0 ∧ w = 0 := by
  have he := congrArg ((f.algebra n).d n) e
  rw [newGen_d,← Hom.map_d] at he
  have hd := (f.gens n).incl_injective _ he
  have hw : w = 0 := by
    apply Subtype.ext
    change w.val = 0
    rw [← f.rel_class,A.zero_iff]
    exact ⟨a,hd.symm⟩
  subst w
  rw [map_zero,Submodule.coe_zero] at hd
  let z : A.Z n := ⟨a,hd.symm⟩
  have hc : B.representatives n v.val = f.mapZ n z := by
    have e' := congrArg ((f.extend n).map n) e
    rw [extend_gen,map_zero,add_zero,extend_old] at e'
    exact Subtype.ext e'
  refine ⟨Subtype.ext ?_,rfl⟩
  apply Submodule.disjoint_def.mp (f.add_compl n).disjoint _ _ v.property
  exact ⟨A.toH n z,by rw [mapH_toH,← hc,toH_representatives]⟩

end Hom

namespace Minimal
variable (B : DGA k)

def generator (n : ℕ) : (generators B n).V →ₗ[k] (limit B).obj (n+2) :=
  ((inclusion B (n+1)).map (n+2)).comp (generators B n).generator

def generatorQ (n : ℕ) : (generators B n).V →ₗ[k] (limit B).Q (n+2) :=
  ((limit B).decomposable (n+2)).mkQ.comp (generator B n)

lemma old_product (x : (model B n).obj (n+2)) :
    (inclusion B n).map (n+2) x ∈ (limit B).decomposable (n+2) :=
  (inclusion B n).map_decomposable (generated B n _ (by omega) x)

lemma product_old (x : (limit B).obj (n+2)) (h : x ∈ (limit B).decomposable (n+2)) :
    ∃ a, (inclusion B n).map (n+2) a = x :=
  (inclusion B n).contains_products (n+2)
    (fun _ hi => (inclusion_bij B (by omega)).2) h

lemma generatorQ_inj (n : ℕ) : Function.Injective (generatorQ B n) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  change ((limit B).decomposable (n+2)).mkQ (generator B n v) = 0 at hv
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hv
  obtain ⟨a,ha⟩ := product_old B _ hv
  rw [← inclusion_edge] at ha
  have he := inclusion_inj B (n+1) (n+2) ha.symm
  have hc := (compare B n).newGen_not_old (n := n+2) v.1 v.2 a he
  exact Prod.ext hc.1 hc.2

lemma split (x : (limit B).obj (n+2)) :
    ∃ a v, (inclusion B n).map (n+2) a + generator B n v = x := by
  obtain ⟨y,rfl⟩ := (inclusion_bij B (n := n+1) (i := n+2) le_rfl).2 x
  obtain ⟨a,v,he⟩ := (generators B n).at_degree (reduced B n) (by omega) y
  refine ⟨a,v,?_⟩
  rw [← inclusion_edge]
  exact ((map_add ((inclusion B (n+1)).map (n+2)) _ _).symm).trans (congrArg _ he)

lemma generatorQ_surj (n : ℕ) : Function.Surjective (generatorQ B n) := by
  intro x
  obtain ⟨z,rfl⟩ := ((limit B).decomposable (n+2)).mkQ_surjective x
  obtain ⟨a,v,rfl⟩ := split B z
  have h : ((limit B).decomposable (n+2)).mkQ ((inclusion B n).map (n+2) a) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact old_product B a
  exact ⟨v,by rw [map_add,h,zero_add]; rfl⟩

def indecomposables (n : ℕ) : (generators B n).V ≃ₗ[k] (limit B).Q (n+2) :=
  LinearEquiv.ofBijective _ ⟨generatorQ_inj B n,generatorQ_surj B n⟩

lemma generator_d (v : (generators B n).V) : (limit B).d (n+2) (generator B n v) =
    (inclusion B n).map (n+3) ((generators B n).δ v) := by
  exact ((inclusion B (n+1)).map_d _ ((generators B n).generator v)).symm.trans
    ((congrArg ((inclusion B (n+1)).map (n+3)) ((generators B n).generator_d v)).trans
      (inclusion_edge B n (n+3) _))

end Minimal
end Monodromy.PL.DGA
