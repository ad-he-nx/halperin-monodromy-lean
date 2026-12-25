module

public import ArbitraryMonodromy.RawBuild

@[expose] public section

/-! The polynomial–exterior expansion respects the total grading,
where the total degree is internal weight minus exterior degree.
Consequently a global free expansion identifies each cochain space. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial Monodromy.Pure
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ} {L : List (Od t)} {k m r : ℤ}

theorem neg (L : List (Od t)) (n : ℤ) (hn : n < 0) :
    Subsingleton (columns (wt t) (eqs P L) n) :=
  ⟨fun x y => (Perturbation.columns_negative (degrees P L) hn x).trans
    (Perturbation.columns_negative (degrees P L) hn y).symm⟩

lemma evaluate_degree (p : S t) (hp : IsWeightedHomogeneous (wt t) p n) :
    ∃ x : A.obj n, evaluate P p = embed A n x := by
  refine Closed.polynomial_induction (natural t)
    (fun n p _ => ∃ x : A.obj n, evaluate P p = embed A n x)
    ?_ ?_ ?_ ?_ ?_ p (Closed.integral.mpr hp)
  · intro r _
    exact ⟨r • A.unit,by rw [evaluate_C,map_smul]; rfl⟩
  · intro a _
    exact ⟨P.x a.val,evaluate_X P a⟩
  · intro n _
    exact ⟨0,by rw [map_zero,map_zero]⟩
  · rintro n p q _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩
  · rintro i j p q _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,by rw [map_mul,hx,hy,embed_mul A rfl]⟩

lemma part_low {x : space (eqs P L)} (hx : x ∈ part (wt t) (eqs P L) k m)
    (h : m < k) : x = 0 :=
  (Perturbation.part_low (degrees P L).positive (degrees P L).degrees h).le hx

lemma build_degree (e : (n:ℤ)+k=m) {x : space (eqs P L)}
    (hx : x ∈ part (wt t) (eqs P L) k m) :
    ∃ y : A.obj n, build P L x = embed A n y := by
  induction L generalizing n k m with
  | nil =>
    change x ∈ part (wt t) [] k m at hx
    by_cases h : k = 0
    · subst k
      obtain rfl : m = (n:ℤ) := by omega
      erw [part,ite_eq_left rfl] at hx
      exact evaluate_degree P x hx
    erw [part,ite_eq_right h] at hx
    exact ⟨0,by rw [show x = 0 from hx,map_zero,map_zero]⟩
  | cons a L ih =>
    obtain ⟨u,v⟩ := x
    obtain ⟨hu,hv⟩ := part_pair.mp hx
    obtain ⟨y,hy⟩ := ih e hu
    rw [build_pair,hy]
    change v ∈ part (wt t) (eqs P L) (k-1) (m-((t a.val:ℤ)+1)) at hv
    by_cases h : t a.val ≤ n
    · obtain ⟨z,hz⟩ := ih (n:=n-t a.val) (by omega) hv
      refine ⟨y + A.mul _ _ n (show t a.val + (n-t a.val) = n by omega) (P.x a.val) z,?_⟩
      rw [hz,map_add,symbol,embed_mul A (show t a.val + (n-t a.val) = n by omega)]
    · rw [part_low P hv (by omega),map_zero,mul_zero,add_zero]
      exact ⟨y,rfl⟩

def take (A : DGA ℚ) (i : ℕ) : Total A →ₗ[ℚ] A.obj i :=
  DirectSum.component ℚ ℕ (F A) i

lemma take_embed (x : A.obj i) : take A i (embed A i x) = x :=
  DirectSum.of_eq_same (β := F A) i x

lemma take_other (x : A.obj i) (h : j ≠ i) : take A j (embed A i x) = 0 :=
  DirectSum.of_eq_of_ne (β := F A) i j x h

def rawLinear (L : List (Od t)) (i : ℕ) : columns (wt t) (eqs P L) i →ₗ[ℚ] A.obj i :=
  ((take A i).comp (build P L)).comp (combine _ _ _)

lemma embed_rawLinear (x : columns (wt t) (eqs P L) i) :
    embed A i (rawLinear P L i x) = build P L (combine _ _ _ x) := by
  rw [rawLinear,LinearMap.comp_apply,LinearMap.comp_apply,combine_apply,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨z,hz⟩ := build_degree P (n:=i) rfl (x j).property
  rw [hz,take_embed]

lemma rawLinear_inj (nd : L.Nodup) (i : ℕ) : Function.Injective (rawLinear P L i) := by
  intro x y he
  apply combine_inj (wt t) (eqs P L) (i:ℤ)
  apply build_injective P nd
  rw [← embed_rawLinear,← embed_rawLinear,he]

lemma rawLinear_mem (i : ℕ) (x : space (eqs P L)) :
    take A i (build P L x) ∈ LinearMap.range (rawLinear P L i) := by
  let R := (LinearMap.range (rawLinear P L i)).comap ((take A i).comp (build P L))
  have hr : R = ⊤ := by
    apply parts_span (wt t)
    intro k m y hy
    change take A i (build P L y) ∈ LinearMap.range (rawLinear P L i)
    rcases lt_or_ge m k with hm|hm
    · rw [part_low P hy hm,map_zero,map_zero]
      exact Submodule.zero_mem _
    by_cases h : (i:ℤ)+k=m
    · subst m
      obtain ⟨c,hc⟩ := combine_single (i:=k) (n:=i) (w:=wt t) (F:=eqs P L) ⟨y,hy⟩
      exact ⟨c,congrArg ((take A i).comp (build P L)) hc⟩
    · obtain ⟨z,hz⟩ := build_degree P (n:=(m-k).toNat) (by omega) hy
      rw [hz,take_other z (by omega)]
      exact Submodule.zero_mem _
  change x ∈ R
  rw [hr]
  exact Submodule.mem_top

lemma rawLinear_surj (h : Function.Surjective (build P L)) (i : ℕ) :
    Function.Surjective (rawLinear P L i) := by
  intro y
  obtain ⟨x,hx⟩ := h (embed A i y)
  have he := rawLinear_mem P i x
  rwa [hx,take_embed] at he

def E (nd : L.Nodup) (h : Function.Surjective (build P L)) (i : ℕ) :
    columns (wt t) (eqs P L) i ≃ₗ[ℚ] A.obj i :=
  LinearEquiv.ofBijective _ ⟨rawLinear_inj P nd i,rawLinear_surj P h i⟩

lemma embed_E (nd : L.Nodup) (h : Function.Surjective (build P L))
    (x : columns (wt t) (eqs P L) i) :
    embed A i (E P nd h i x) = build P L (combine _ _ _ x) :=
  embed_rawLinear P x

end Monodromy.PL.Raw
