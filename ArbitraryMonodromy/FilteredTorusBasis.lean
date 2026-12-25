module

public import ArbitraryMonodromy.FilteredTorusNeg

@[expose] public section

/-! A basis of torus cohomology indexed by the subsets of the
coordinate indices of the indicated cardinality. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}
open Module Finset

def empty (n : ℕ) : idx n 0 := ⟨∅,card_empty⟩

def one (a : Fin n) : idx n 1 := ⟨{a},card_singleton a⟩

def two (a b : Fin n) (h : a < b) : idx n 2 := ⟨{a,b},by simp [h.ne]⟩

def skip (s : idx n i) : idx (n+1) i := ⟨s.val.map (Fin.succEmb n),by rw [card_map,s.property]⟩

lemma skip_zero (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by
  intro h
  obtain ⟨a,_,he⟩ := mem_map.mp h
  exact Fin.succ_ne_zero a he

def take (s : idx n i) : idx (n+1) (i+1) :=
  ⟨insert 0 (s.val.map (Fin.succEmb n)),by rw [card_insert_of_notMem (skip_zero s.val),card_map,s.property]⟩

lemma take_inj : Function.Injective (take (n:=n) (i:=i)) := by
  intro s t e
  have he := congrArg (fun z : idx (n+1) (i+1) => z.val.erase 0) e
  change (insert 0 (s.val.map (Fin.succEmb n))).erase 0 =
    (insert 0 (t.val.map (Fin.succEmb n))).erase 0 at he
  rw [erase_insert (skip_zero _),erase_insert (skip_zero _)] at he
  exact Subtype.ext (map_injective _ he)

lemma skip_ne_take (s : idx n (i+1)) (t : idx n i) : skip s ≠ take t := by
  intro he
  apply skip_zero s.val
  change (0 : Fin (n+1)) ∈ (skip s).val
  rw [he]
  exact mem_insert_self _ _

lemma drop (s : Finset (Fin (n+1))) (hs : 0 ∉ s) :
    ∃ t : Finset (Fin n), t.map (Fin.succEmb n) = s := by
  refine ⟨univ.filter (fun j => j.succ ∈ s),?_⟩
  ext j
  refine Fin.cases ?_ (fun a => ?_) j
  · exact iff_of_false (skip_zero _) hs
  · simp [Fin.succEmb]

def branches : idx n (i+1) ⊕ idx n i → idx (n+1) (i+1) := Sum.elim skip take

lemma branches_bijective : Function.Bijective (branches (n:=n) (i:=i)) := by
  constructor
  · rintro (s|s) (t|t) he
    · exact congrArg Sum.inl (Subtype.ext (map_injective _ (congrArg Subtype.val he)))
    · exact (skip_ne_take s t he).elim
    · exact (skip_ne_take t s he.symm).elim
    · exact congrArg Sum.inr (take_inj he)
  · intro s
    by_cases h : 0 ∈ s.val
    · obtain ⟨t,ht⟩ := drop (s.val.erase 0) (notMem_erase _ _)
      have hc : t.card = i := by
        rw [← card_map (Fin.succEmb n),ht,card_erase_of_mem h,s.property]
        omega
      exact ⟨Sum.inr ⟨t,hc⟩,Subtype.ext
        ((congrArg (insert 0) ht).trans (insert_erase h))⟩
    · obtain ⟨t,ht⟩ := drop s.val h
      have hc : t.card = i+1 := by rw [← card_map (Fin.succEmb n),ht,s.property]
      exact ⟨Sum.inl ⟨t,hc⟩,Subtype.ext ht⟩

def unionEquiv (n i : ℕ) : (idx n (i+1) ⊕ idx n i) ≃ idx (n+1) (i+1) :=
  Equiv.ofBijective _ branches_bijective

def scalarIso (k : Type) [Field k] (n : ℕ) : k ≃ₗ[k] H k (Space n) 0 := by
  letI := connected n
  exact LinearEquiv.ofBijective ((LinearMap.id (R:=k) (M:=k)).smulRight (oneH k (Space n)))
    ⟨Contractible.one_injective (Classical.arbitrary (Space n)),MV.connected_scalar⟩

@[instance_reducible] def zeroIdx (n : ℕ) : Unique (idx n 0) :=
  ⟨⟨empty n⟩,fun s => Subtype.ext (card_eq_zero.mp s.property)⟩

def basis (k : Type) [Field k] : ∀ n i : ℕ, Basis (idx n i) k (H k (Space n) i)
  | n,0 => by
    letI := zeroIdx n
    exact (Basis.singleton (idx n 0) k).map (scalarIso k n)
  | 0,i+1 => by
    letI : IsEmpty (idx 0 (i+1)) := ⟨fun s => by
      have h := card_le_univ s.val
      rw [s.property,Fintype.card_fin] at h
      omega⟩
    letI := higher k 0 (i+1) (by omega)
    exact Basis.empty _
  | n+1,i+1 =>
    (((basis k n (i+1)).prod (basis k n i)).map (step k n i)).reindex (unionEquiv n i)

lemma basis_zero (k : Type) [Field k] (n : ℕ) :
    basis k n 0 (empty n) = oneH k (Space n) := by
  rw [basis,Basis.map_apply,Basis.singleton_apply]
  exact one_smul k (oneH k _)

lemma basis_skip (k : Type) [Field k] (s : idx n (i+1)) :
    basis k (n+1) (i+1) (skip s) = mapH k (tail n) (i+1) (basis k n (i+1) s) := by
  change basis k (n+1) (i+1) (unionEquiv n i (.inl s)) = _
  rw [basis,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply,Basis.prod_apply]
  exact step_left _

lemma basis_take (k : Type) [Field k] (s : idx n i) :
    basis k (n+1) (i+1) (take s) = multiply k n i (basis k n i s) := by
  change basis k (n+1) (i+1) (unionEquiv n i (.inr s)) = _
  rw [basis,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply,Basis.prod_apply]
  exact step_right _

end Monodromy.Singular.Torus
