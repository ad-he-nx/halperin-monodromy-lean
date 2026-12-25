module

public import ArbitraryMonodromy.FilteredHirsch
public import ArbitraryMonodromy.FilteredMinimalRigidity

@[expose] public section

/-! An odd-generator extension adds exactly one indecomposable in
the degree of its generator and none in any other degree. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l p q r : ℕ}

namespace Hirsch
variable (z : A.Z (n+1))

def constant (i : ℕ) : (E z).obj i →ₗ[k] A.obj i :=
  (LinearMap.fst k _ _).comp (decode z i)

lemma constant_ι (a : A.obj i) : constant z i ((ι z).map i a) = a := rfl
lemma constant_ε : constant z n (ε z) = 0 := by
  rw [constant,LinearMap.comp_apply,decode_ε]
  rfl

lemma constant_mul (e : i+j=l) (x : (E z).obj i) (y : (E z).obj j) :
    constant z l ((E z).mul i j l e x y) =
      A.mul i j l e (constant z i x) (constant z j y) := by
  rw [constant,LinearMap.comp_apply,decode_mul]
  rfl

def constantQ (i : ℕ) : (E z).Q i →ₗ[k] A.Q i :=
  ((E z).decomposable i).mapQ (A.decomposable i) (constant z i) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,l,e,hj,hl,x,y,rfl⟩
    exact Submodule.subset_span ⟨j,l,e,hj,hl,_,_,(constant_mul z e x y).symm⟩)

lemma constantQ_ι (a : A.Q i) : constantQ z i ((ι z).mapQ i a) = a := by
  obtain ⟨a,rfl⟩ := (A.decomposable i).mkQ_surjective a
  rfl

def genQ : (E z).Q n := ((E z).decomposable n).mkQ (ε z)

lemma constantQ_gen : constantQ z n (genQ z) = 0 := by
  change (A.decomposable n).mkQ (constant z n (ε z)) = 0
  rw [constant_ε,map_zero]

lemma ε_ne (u : A.unit ≠ 0) : ε z ≠ 0 := by
  intro he
  apply u
  apply (independent z (i:=0) rfl 0 A.unit _).2
  erw [map_zero,zero_add,monomial_apply,(ι z).map_unit,(E z).mul_one,he]

variable [CharZero k]

lemma genQ_ne (u : A.unit ≠ 0) (hn : Odd n) : genQ z ≠ 0 := by
  intro he
  unfold genQ at he
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at he
  have hs : ∀ i < n, Function.Surjective ((ι z).map i) := by
    intro i hi x
    obtain ⟨a,ha⟩ := below z hn hi x
    exact ⟨a,ha.symm⟩
  obtain ⟨a,ha⟩ := (ι z).contains_products n hs he
  have hz : a = 0 := by
    have := congrArg (constant z n) ha
    rwa [constant_ι,constant_ε] at this
  rw [hz,map_zero] at ha
  exact ε_ne z u ha.symm

def other (hn : Odd n) (hi : i ≠ n) : A.Q i ≃ₗ[k] (E z).Q i :=
  LinearEquiv.ofBijective ((ι z).mapQ i) ⟨Function.LeftInverse.injective (constantQ_ι z),by
    intro x
    obtain ⟨x,rfl⟩ := ((E z).decomposable i).mkQ_surjective x
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · obtain ⟨a,rfl⟩ := below z hn hlt x
      exact ⟨(A.decomposable i).mkQ a,rfl⟩
    have e : n+(i-n)=i := by omega
    obtain ⟨a,b,rfl⟩ := decompose z hn e x
    have hm : monomial z e b ∈ (E z).decomposable i :=
      Submodule.subset_span ⟨n,i-n,e,hn.pos,by omega,ε z,(ι z).map _ b,rfl⟩
    have he : ((E z).decomposable i).mkQ (monomial z e b) = 0 := by
      rwa [← LinearMap.mem_ker,Submodule.ker_mkQ]
    rw [map_add,he,add_zero]
    exact ⟨(A.decomposable i).mkQ a,rfl⟩⟩

def same (hn : Odd n) (r : A.Reduced) (u : A.unit ≠ 0) : (A.Q n × k) ≃ₗ[k] (E z).Q n :=
  LinearEquiv.ofBijective
    (((ι z).mapQ n).coprod (LinearMap.toSpanSingleton k _ (genQ z))) ⟨by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,c⟩ he
    change (ι z).mapQ n a + c • genQ z = 0 at he
    have ha := congrArg (constantQ z n) he
    rw [map_add,map_smul,constantQ_ι,constantQ_gen,smul_zero,add_zero,map_zero] at ha
    rw [ha,map_zero,zero_add] at he
    exact Prod.ext ha ((smul_eq_zero.mp he).resolve_right (genQ_ne z u hn)),by
    intro x
    obtain ⟨x,rfl⟩ := ((E z).decomposable n).mkQ_surjective x
    obtain ⟨a,b,rfl⟩ := decompose z hn (i:=0) rfl x
    obtain ⟨c,rfl⟩ := r.degreeZero b
    refine ⟨((A.decomposable n).mkQ a,c),?_⟩
    erw [map_smul,monomial_apply,(ι z).map_unit,(E z).mul_one,map_add,map_smul]
    rfl⟩

end Hirsch
end Monodromy.PL.DGA
