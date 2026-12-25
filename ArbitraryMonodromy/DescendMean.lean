module

public import ArbitraryMonodromy.DescendFiniteHurewicz

@[expose] public section

/-! A translation-invariant scalar functional on all functions on a
torsion abelian group. On a finite family of translation differences
one can successively average over the cyclic groups involved. Thus
their span contains no nonzero constants. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open Finset
variable {k G : Type} [Field k] [Group G]

structure Mean (k G : Type) [Field k] [Group G] where
  map : (G → k) →ₗ[k] k
  constant : ∀ a : k, map (fun _ => a) = a
  shift : ∀ (g : G) x, map (fun h => x (g*h)) = map x
  comm : ∀ g h : G, g*h = h*g

namespace Mean

def tr (g : G) : (G → k) →ₗ[k] (G → k) where
  toFun x h := x (g*h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equivariant (f : (G → k) →ₗ[k] (G → k)) :=
  ∀ g x, f (tr g x) = tr g (f x)

def diffs (k G : Type) [Field k] [Group G] : Submodule k (G → k) :=
  Submodule.span k {z | ∃ (g : G) (x : G → k), z = tr g x - x}

variable [CharZero k] (comm : ∀ g h : G, g*h = h*g)
    (tor : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g^n = 1)

include comm tor in
lemma kill {x : G → k} (hx : x ∈ diffs k G) :
    ∃ f : (G → k) →ₗ[k] (G → k), equivariant f ∧ (∀ a, f (fun _ => a) = fun _ => a) ∧
      ∀ t : (G → k) →ₗ[k] (G → k), equivariant t → f (t x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,x,rfl⟩ := hz
    obtain ⟨n,hn,he⟩ := tor g
    let f : (G → k) →ₗ[k] (G → k) := (n:k)⁻¹ • ∑ i ∈ range n, tr (g^i)
    have h (x : G → k) (a : G) :
        f x a = (n:k)⁻¹ • ∑ i ∈ range n, x (g^i*a) := by
      simp only [f,LinearMap.smul_apply,Pi.smul_apply,LinearMap.sum_apply,Finset.sum_apply]
      rfl
    refine ⟨f,?_,?_,?_⟩
    · intro a x
      funext b
      change f (tr a x) b = f x (a*b)
      rw [h,h]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      change x (a*(g^i*b)) = _
      rw [←mul_assoc,comm a,mul_assoc]
    · intro a
      funext b
      rw [h,sum_const,card_range,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
      exact Nat.cast_ne_zero.mpr hn.ne'
    · intro t ht
      rw [map_sub,ht]
      funext a
      rw [h]
      have e : ∑ i ∈ range n, (tr g (t x) - t x) (g^i*a) = 0 := by
        convert sum_range_sub (fun i => t x (g^i*a)) n using 1
        · exact sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc];rfl
        · rw [he,pow_zero,sub_self]
      rw [e,smul_zero]
      rfl
  | zero => exact ⟨LinearMap.id,fun _ _ => rfl,fun _ => rfl,fun t _ => map_zero t⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,cf,zf⟩ := hx
    obtain ⟨g,hg,cg,zg⟩ := hy
    refine ⟨f.comp g,fun a x => (congrArg f (hg a x)).trans (hf a (g x)),
      fun a => by rw [LinearMap.comp_apply,cg,cf],?_⟩
    intro t ht
    have e := zf (g.comp t) (fun a z => (congrArg g (ht a z)).trans (hg a (t z)))
    rw [map_add,LinearMap.comp_apply,map_add,zg t ht,add_zero]
    exact e
  | smul a x _ hx =>
    obtain ⟨f,hf,cf,zf⟩ := hx
    exact ⟨f,hf,cf,fun t ht => by rw [map_smul,map_smul,zf t ht,smul_zero]⟩

def make (k : Type) [Field k] [CharZero k] (comm : ∀ g h : G, g*h = h*g)
    (tor : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g^n = 1) : Mean k G := by
  let d := diffs k G
  let i := d.mkQ.comp LinearMap.const
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨f,_,cf,zf⟩ := kill comm tor (x := fun _ => a) ((Submodule.Quotient.mk_eq_zero d).mp ha)
    exact congrFun ((cf a).symm.trans (zf LinearMap.id (fun _ _ => rfl))) 1
  let e := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨e.choose.comp d.mkQ,fun a => LinearMap.congr_fun e.choose_spec a,?_,comm⟩
  intro g x
  exact congrArg e.choose ((Submodule.Quotient.eq d).mpr (Submodule.subset_span ⟨g,x,rfl⟩))

end Mean
end Monodromy.Singular.LoopOps
