module

public import ArbitraryMonodromy.Laurent

@[expose] public section

/-! Regular images of split tori are Zariski connected over an infinite
field. In fact any two nonempty relative opens intersect. -/

noncomputable section
namespace Monodromy.Torus
open Polynomial Filter
universe u v w
variable {k : Type u} [Field k] {J : Type v} {G : Type w}

namespace Line

lemma nonvanishing (x y : J → kˣ) {f : (J → kˣ) → k} (h : f ∈ laurent k J)
    (ne : f x ≠ 0 ∨ f y ≠ 0) : ∀ᶠ t : k in cofinite, f (path x y t) ≠ 0 := by
  obtain ⟨p,q,a,b,c,d,e⟩ := fraction x y h
  have hn : p ≠ 0 := by
    rintro rfl
    rcases ne with n | n
    · exact mul_ne_zero n a (c.symm.trans eval_zero)
    · exact mul_ne_zero n b (d.symm.trans eval_zero)
  filter_upwards [e,avoids hn] with t he ht
  rw [he] at ht
  exact left_ne_zero_of_mul ht

end Line

variable (R : Subalgebra k (G → k)) (f : (J → kˣ) → G)

def Regular : Prop := ∀ g ∈ R, (fun t => g (f t)) ∈ laurent k J

theorem connected [Infinite k] (h : Regular R f) :
    @IsPreconnected G (Zariski.space R) (Set.range f) := by
  let := Zariski.space R
  rintro U V hu hv _ ⟨_,⟨x,rfl⟩,hx⟩ ⟨_,⟨y,rfl⟩,hy⟩
  obtain ⟨a,ha,na,hU⟩ := hu (f x) hx
  obtain ⟨b,hb,nb,hV⟩ := hv (f y) hy
  obtain ⟨t,ta,tb⟩ := ((Line.nonvanishing x y (h a ha) (Or.inl na)).and
    (Line.nonvanishing x y (h b hb) (Or.inr nb))).exists
  exact ⟨_,⟨Line.path x y t,rfl⟩,hU _ ta,hV _ tb⟩

end Monodromy.Torus
