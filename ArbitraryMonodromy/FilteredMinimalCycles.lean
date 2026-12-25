module

public import ArbitraryMonodromy.SingularGeneratorQ

@[expose] public section

/-! Elementary lifting of cycles through a quasi-isomorphism and
the functor on indecomposables. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A B C : DGA k} {i j l n : ℕ}

namespace Hom
variable (f : A.Hom B)

def mapQ (i : ℕ) : A.Q i →ₗ[k] B.Q i :=
  (A.decomposable i).mapQ (B.decomposable i) (f.map i)
    (fun _ hx => f.map_decomposable hx)

lemma mapQ_mk (x : A.obj i) :
    f.mapQ i ((A.decomposable i).mkQ x) = (B.decomposable i).mkQ (f.map i x) := rfl

lemma mapQ_comp (g : B.Hom C) (i : ℕ) :
    (g.comp f).mapQ i = (g.mapQ i).comp (f.mapQ i) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (A.decomposable i).mkQ_surjective x
  rfl

lemma mapQ_bijective (bij : ∀ i, Function.Bijective (f.map i)) (i : ℕ) :
    Function.Bijective (f.mapQ i) := by
  have he : B.decomposable i ≤ (A.decomposable i).map (f.map i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,e,hu,hv,x,y,rfl⟩
    obtain ⟨a,rfl⟩ := (bij u).2 x
    obtain ⟨b,rfl⟩ := (bij v).2 y
    exact ⟨_,Submodule.subset_span ⟨u,v,e,hu,hv,a,b,rfl⟩,f.map_mul _ _ _ e _ _⟩
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x,rfl⟩ := (A.decomposable i).mkQ_surjective x
    rw [f.mapQ_mk,← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
    obtain ⟨y,hy,heq⟩ := he hx
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ,← (bij i).1 heq]
    exact hy
  · intro y
    obtain ⟨y,rfl⟩ := (B.decomposable i).mkQ_surjective y
    obtain ⟨x,rfl⟩ := (bij i).2 y
    exact ⟨(A.decomposable i).mkQ x,rfl⟩

lemma cycles_onto (q : f.QuasiIso) (s : ∀ j, j+1=i → Function.Surjective (f.map j))
    (y : B.obj i) (hy : B.d i y = 0) : ∃ x, A.d i x = 0 ∧ f.map i x = y := by
  let z : B.Z i := ⟨y,hy⟩
  obtain ⟨a,ha⟩ := (q i).2 (B.toH i z)
  obtain ⟨x,rfl⟩ := A.onto i a
  rw [f.mapH_toH] at ha
  cases i with
  | zero => exact ⟨x.val,x.property,congrArg Subtype.val (B.zero_injective ha)⟩
  | succ i =>
    rw [← sub_eq_zero,← map_sub,B.zero_iff] at ha
    obtain ⟨b,hb⟩ := ha
    obtain ⟨u,rfl⟩ := s i rfl b
    change B.d i (f.map i u) = f.map (i+1) x.val - y at hb
    refine ⟨x.val - A.d i u,?_,?_⟩
    · rw [map_sub,A.closed_of_mem,A.dd,sub_zero]
    · rw [map_sub,f.map_d,hb,sub_sub_cancel]

lemma exact_of_image (q : f.QuasiIso) (x : A.obj (i+1)) (hx : A.d (i+1) x = 0)
    (b : B.obj i) (hb : B.d i b = f.map (i+1) x) : ∃ a, A.d i a = x := by
  let z : A.Z (i+1) := ⟨x,hx⟩
  apply (A.zero_iff z).mp
  apply (q (i+1)).1
  rw [f.mapH_toH,map_zero,B.zero_iff]
  exact ⟨b,hb⟩

lemma kernel_closed (q : f.QuasiIso) (low : ∀ j < i, Function.Bijective (f.map j))
    (x : A.obj i) (hx : A.d i x = 0) (he : f.map i x = 0) : x = 0 := by
  cases i with
  | zero =>
    let z : A.Z 0 := ⟨x,hx⟩
    have hz : f.mapZ 0 z = 0 := Subtype.ext he
    have h : A.toH 0 z = 0 := (q 0).1 (by rw [f.mapH_toH,hz,map_zero,map_zero])
    exact congrArg Subtype.val (A.zero_injective (h.trans (map_zero _).symm))
  | succ i =>
    obtain ⟨u,rfl⟩ := f.exact_of_image q x hx 0 ((map_zero _).trans he.symm)
    have hu : B.d i (f.map i u) = 0 := (f.map_d i u).symm.trans he
    obtain ⟨v,hv,hev⟩ := f.cycles_onto q (fun j _ => (low j (by omega)).2) _ hu
    rwa [← (low i (by omega)).1 hev]

lemma lift_of_d (q : f.QuasiIso) (low : ∀ j < i, Function.Bijective (f.map j))
    (y : B.obj i) (x : A.obj (i+1)) (hx : A.d (i+1) x = 0)
    (he : f.map (i+1) x = B.d i y) : ∃ a, f.map i a = y := by
  obtain ⟨a,rfl⟩ := f.exact_of_image q x hx y he.symm
  have hc : B.d i (y - f.map i a) = 0 := by rw [map_sub,← f.map_d,he,sub_self]
  obtain ⟨b,_,hb⟩ := f.cycles_onto q (fun j _ => (low j (by omega)).2) _ hc
  exact ⟨b+a,by rw [map_add,hb,sub_add_cancel]⟩

end Hom
end Monodromy.PL.DGA
