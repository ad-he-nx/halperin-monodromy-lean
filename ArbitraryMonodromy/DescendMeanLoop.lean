module

public import ArbitraryMonodromy.DescendMeanCohomology

@[expose] public section

/-! The invariant summand for arbitrary torsion fundamental groups of
loop spaces. Each class on the constant component extends to an
invariant class on the whole space of loops. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open Scalar
variable {k X : Type} [Field k] [TopologicalSpace X] {b : X} {n : ℕ}

lemma extend_all (x : H k (K b) n) :
    ∃ z : H k (O b) n, ∀ g, mapH k (inc (K b)) n (op k n g z) = x := by
  obtain ⟨y,hy,_⟩ := extend x
  obtain ⟨z,hz⟩ := Pieces.prescribe tag tag_path (fun g =>
    mapH k (inc (Pieces.part tag g)) n (op k n g⁻¹ y))
  refine ⟨z,fun g => ?_⟩
  let a : C(K b,Pieces.part tag g) := ⟨fun u => ⟨shift g u.val,by
    change tag (shift g u.val) = g
    rw [shift_tag,show tag u.val = 1 from u.property,one_mul]⟩,by fun_prop⟩
  have he := congrArg (mapH k a n) (hz g)
  rw [mapH,mapH,←LinearMap.comp_apply,←LinearMap.comp_apply,←induce_comp] at he
  change mapH k ((shift g).comp (inc (K b))) n z =
    mapH k ((shift g).comp (inc (K b))) n (op k n g⁻¹ y) at he
  rw [mapH,induce_comp,LinearMap.comp_apply,LinearMap.comp_apply] at he
  change mapH k (inc (K b)) n (op k n g z) =
    mapH k (inc (K b)) n (op k n g (op k n g⁻¹ y)) at he
  rwa [op_mul,mul_inv_cancel,op_one,hy] at he

namespace Mean
variable (m : Mean k (FundamentalGroup X b))

def average (n : ℕ) : H k (O b) n →ₗ[k] H k (O b) n :=
  m.onH.comp (LinearMap.pi fun g => op k n g)

lemma average_apply (x : H k (O b) n) :
    m.average n x = m.onH (fun g => op k n g x) := rfl

lemma average_right (g : FundamentalGroup X b) (x : H k (O b) n) :
    m.average n (op k n g x) = m.average n x := by
  rw [average_apply,average_apply,← m.onH_shift g (fun a => op k n a x)]
  exact congrArg m.onH (funext fun a => (op_mul a g x).trans
    (congrArg (fun t => op k n t x) (m.comm a g)))

lemma average_left (g : FundamentalGroup X b) (x : H k (O b) n) :
    op k n g (m.average n x) = m.average n x := by
  rw [average_apply,op,m.onH_map]
  exact (congrArg m.onH (funext fun a => op_mul g a x)).trans
    (m.onH_shift g (fun a => op k n a x))

lemma average_fix {x : H k (O b) n} (hx : ∀ g : FundamentalGroup X b, op k n g x = x) :
    m.average n x = x := by
  rw [average_apply,funext hx,m.onH_const]

lemma average_onto (x : H k (K b) n) :
    ∃ z : H k (O b) n, mapH k (inc (K b)) n (m.average n z) = x := by
  obtain ⟨z,hz⟩ := extend_all x
  exact ⟨z,by rw [average_apply,m.onH_map,funext hz,m.onH_const]⟩

lemma average_zero (x : H k (O b) n) :
    mapH k (inc (K b)) n (m.average n x) = 0 ↔ m.average n x = 0 := by
  refine ⟨fun hx => detect _ (fun g => ?_),fun hx => by rw [hx,map_zero]⟩
  rwa [average_left]

end Mean
end Monodromy.Singular.LoopOps
