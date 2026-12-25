module

public import ArbitraryMonodromy.DescendLoopComponents

@[expose] public section

/-! Averaging the translations of the loop space over its finitely
many components and restricting to the constant component. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open CategoryTheory Scalar
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}

lemma extend (x : H k (K b) n) :
    ∃ z : H k (O b) n, mapH k (inc (K b)) n z = x ∧
      ∀ g : FundamentalGroup X b, g ≠ 1 → mapH k (inc (K b)) n (op k n g z) = 0 := by
  classical
  let f : ∀ g : FundamentalGroup X b, H k (Pieces.part tag g) n :=
    fun g => if e : g = 1 then e.symm ▸ x else 0
  obtain ⟨z,hz⟩ := Pieces.prescribe tag tag_path f
  refine ⟨z,by simpa only [f,dite_eq_left rfl] using hz 1,?_⟩
  intro g hg
  let a : C(K b,Pieces.part tag g) := ⟨fun u => ⟨shift g u.val,by
    change tag (shift g u.val) = g
    rw [shift_tag,show tag u.val = 1 from u.property,one_mul]⟩,by fun_prop⟩
  have he := congrArg (mapH k a n) (hz g)
  have fz : f g = 0 := dite_eq_right hg
  rw [fz,map_zero,mapH,mapH,← LinearMap.comp_apply,←induce_comp] at he
  rw [op,mapH,mapH,←LinearMap.comp_apply,←induce_comp]
  exact he

variable [Fintype (FundamentalGroup X b)]

def avg (k : Type) [Field k] (b : X) [Fintype (FundamentalGroup X b)] (n : ℕ) :
    H k (O b) n →ₗ[k] H k (O b) n :=
  (Fintype.card (FundamentalGroup X b) : k)⁻¹ • ∑ g : FundamentalGroup X b, op k n g

lemma avg_apply (x : H k (O b) n) : avg k b n x =
    (Fintype.card (FundamentalGroup X b) : k)⁻¹ • ∑ g : FundamentalGroup X b, op k n g x := by
  rw [avg,LinearMap.smul_apply,LinearMap.sum_apply]

lemma avg_right (g : FundamentalGroup X b) (x : H k (O b) n) :
    avg k b n (op k n g x) = avg k b n x := by
  rw [avg_apply,avg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => op_mul h g x)

lemma avg_left (g : FundamentalGroup X b) (x : H k (O b) n) :
    op k n g (avg k b n x) = avg k b n x := by
  rw [avg_apply,map_smul,map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => op_mul g h x)

variable [CharZero k]

lemma avg_fix {x : H k (O b) n} (hx : ∀ g : FundamentalGroup X b, op k n g x = x) :
    avg k b n x = x := by
  rw [avg_apply]
  simp_rw [hx]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma avg_onto (x : H k (K b) n) :
    ∃ z : H k (O b) n, mapH k (inc (K b)) n (avg k b n z) = x := by
  classical
  obtain ⟨z,hz,hg⟩ := extend x
  let c : k := Fintype.card (FundamentalGroup X b)
  refine ⟨c • z,?_⟩
  have hsum : ∑ g : FundamentalGroup X b, mapH k (inc (K b)) n (op k n g z) = x := by
    rw [Finset.sum_eq_single 1,op_one,hz]
    · exact fun g _ e => hg g e
    · simp
  rw [map_smul,map_smul,avg_apply,map_smul,map_sum,hsum]
  exact smul_inv_smul₀ (show c ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero) x

omit [CharZero k] in
lemma avg_zero (x : H k (O b) n) :
    mapH k (inc (K b)) n (avg k b n x) = 0 ↔ avg k b n x = 0 := by
  refine ⟨fun hx => detect _ (fun g => ?_),fun hx => by rw [hx,map_zero]⟩
  rwa [avg_left]

end Monodromy.Singular.LoopOps
