module

public import ArbitraryMonodromy.Substitution

@[expose] public section

/-! Regularity after eliminating a variable, and the induced isomorphism
on the graded quotient. We track membership in every prefix ideal. -/

namespace Monodromy
variable {k A B C : Type*} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    {V : ℤ → Submodule k A} {W : ℤ → Submodule k B} {U : ℤ → Submodule k C}

structure GradedIso (V : ℤ → Submodule k A) (W : ℤ → Submodule k B) where
  alg : A ≃ₐ[k] B
  mem : ∀ d x, alg x ∈ W d ↔ x ∈ V d

def GradedIso.refl (V : ℤ → Submodule k A) : GradedIso V V :=
  ⟨AlgEquiv.refl, fun _ _ => Iff.rfl⟩

def GradedIso.trans (e : GradedIso V W) (f : GradedIso W U) : GradedIso V U :=
  ⟨e.alg.trans f.alg, fun d x => (f.mem _ _).trans (e.mem d x)⟩

def GradedIso.symm (e : GradedIso V W) : GradedIso W V :=
  ⟨e.alg.symm, fun d x => by rw [← e.mem, e.alg.apply_symm_apply]⟩

namespace Elimination.Substitution
open MvPolynomial
variable {ι κ : Type*}
local notation "S" => MvPolynomial ι k
local notation "T" => MvPolynomial κ k
variable {w : ι → ℤ} {v : κ → ℤ} {f : MvPolynomial ι k}
    {J : Ideal (MvPolynomial ι k)} {K : Ideal (MvPolynomial κ k)} {F : List (MvPolynomial ι k)}
    (p : Substitution w v f)

lemma cut_mem (h : ∀ x, p.down x ∈ K ↔ x ∈ J) (y x : S) :
    p.down x ∈ cut K (p.down y) ↔ x ∈ cut J y := by
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := cut_iff.mp hx
    exact cut_iff.mpr ⟨p.up z, (h _).mp (by rwa [map_sub, map_mul, p.right])⟩
  · intro hx
    obtain ⟨z,hz⟩ := cut_iff.mp hx
    exact cut_iff.mpr ⟨p.down z, by rw [← map_mul, ← map_sub]; exact (h _).mpr hz⟩

lemma tail (h : ∀ x, p.down x ∈ K ↔ x ∈ J) (reg : RegularTail J F) :
    RegularTail K (F.map p.down) ∧
    ∀ x, p.down x ∈ joinList K (F.map p.down) ↔ x ∈ joinList J F := by
  induction F generalizing J K with
  | nil => simpa [RegularTail]
  | cons y l ih =>
    obtain ⟨hr, he⟩ := ih (p.cut_mem h y) reg.2
    rw [List.map_cons, join_cons, join_cons]
    refine ⟨⟨?_, hr⟩,he⟩
    intro z hz
    rw [← p.right z, h]
    exact reg.1 _ ((h _).mp (by rwa [map_mul, p.right]))

lemma quotient (h : ∀ x, p.down x ∈ K ↔ x ∈ J) : Nonempty (GradedIso (piece w J) (piece v K)) := by
  let φ := Ideal.quotientMapₐ K p.down (I := J) (fun x hx => (h x).mpr hx)
  have he (x : S) : φ (Ideal.Quotient.mk J x) = Ideal.Quotient.mk K (p.down x) := rfl
  have bij : Function.Bijective φ := by
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [he, he, Ideal.Quotient.eq, ← map_sub, h, Ideal.Quotient.eq]
      exact id
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk J (p.up y), by rw [he, p.right]⟩
  refine ⟨⟨AlgEquiv.ofBijective φ bij, ?_⟩⟩
  intro d x
  change φ x ∈ piece v K d ↔ _
  constructor
  · intro hx
    obtain ⟨y, hy, eq⟩ := mem_piece.mp hx
    exact mem_piece.mpr ⟨p.up y, homogeneous_map _ p.up_grade hy,
      bij.1 (by rw [he,p.right,eq])⟩
  · intro hx
    obtain ⟨x, hom, rfl⟩ := mem_piece.mp hx
    exact mem_piece.mpr ⟨_, homogeneous_map _ p.down_grade hom, (he x).symm⟩

include p in
theorem eliminate (reg : RegularList w (f :: F)) (hv : ∀ j, 0 < v j) :
    RegularList v (F.map p.down) ∧
    Nonempty (GradedIso (piece w (Ideal.ofList (f :: F))) (piece v (Ideal.ofList (F.map p.down)))) := by
  have eq (x) : p.down x ∈ (⊥ : Ideal T) ↔ x ∈ cut ⊥ f := by
    rw [Ideal.mem_bot, p.kernel, cut, sup_bot_eq]
  obtain ⟨rg, h⟩ := p.tail eq reg.regular.2
  have ht (x) : p.down x ∈ Ideal.ofList (F.map p.down) ↔ x ∈ Ideal.ofList (f :: F) := by
    simpa [joinList, cut, sup_comm] using h x
  refine ⟨⟨hv,?_,?_,rg⟩,p.quotient ht⟩
  · intro e
    exact reg.proper ((Ideal.eq_top_iff_one _).mpr ((ht 1).mp (by rw [e]; exact Submodule.mem_top)))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨d,hd⟩ := reg.homogeneous x (List.mem_cons_of_mem _ hx)
    exact ⟨d, homogeneous_map _ p.down_grade hd⟩

end Elimination.Substitution
end Monodromy
