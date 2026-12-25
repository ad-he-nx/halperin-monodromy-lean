module

public import ArbitraryMonodromy.FilteredColumn

@[expose] public section

/-! E₁ in column zero is the product of the cohomology groups of the
fibres, for arbitrary pulled-back coefficients. Each later page in
this column embeds in the same product. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}


lemma column_boundary (hr : 1 ≤ r) (z : (complex k π L).Z r (ind n)) :
    z.val ∈ (complex k π L).B r (ind n) ↔
      ∃ y ∈ (complex k π L).F 0 ((n : ℤ)-1), ∀ x, restricted π L n x
        (((complex k π L).d y) n) = restricted π L n x (z.val n) := by
  let A := complex k π L
  have hz : z.val ∈ A.F 0 n := shift_mem (memZ.mp z.property).1 le_rfl (zero_add _)
  rw [memB]
  change (∃ y ∈ A.F (0+1-r) (0+n-1), z.val - A.d y ∈ A.F (0+1) (0+n)) ↔ _
  rw [(bounded k π L).full (by omega : (0 : ℤ)+1-r ≤ 0),zero_add,zero_add]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have hd : A.d y ∈ A.F 0 n := shift_mem (A.differential hy) le_rfl (sub_add_cancel _ _)
  have he := one_mem π (L := L) (n := n) (Submodule.sub_mem _ hz hd)
  apply he.trans
  apply forall_congr'
  intro x
  change restricted π L n x (z.val n - (A.d y) n) = 0 ↔ _
  exact (congrArg (· = 0) (map_sub (restricted π L n x) (z.val n) ((A.d y) n))).to_iff.trans
    (sub_eq_zero.trans eq_comm)

lemma atFibres_zero (hr : 1 ≤ r) (z : (complex k π L).Z r (ind n)) :
    atFibres π hr L n z = 0 ↔ z.val ∈ (complex k π L).B r (ind n) := by
  rw [column_boundary π hr z]
  cases n with
  | zero =>
    constructor
    · intro he
      refine ⟨0,Submodule.zero_mem _,fun x => ?_⟩
      have eq : onCycles π hr L 0 x z = 0 :=
        (D k (fiber π x)).zero_injective _ ((congrFun he x).trans (map_zero _).symm)
      exact (map_zero _).trans (congrArg Subtype.val eq).symm
    · rintro ⟨y,_,he⟩
      funext x
      rw [atFibres_apply]
      have h : onCycles π hr L 0 x z = 0 := Subtype.ext ((he x).symm.trans (map_zero _))
      rw [h,map_zero]
      rfl
  | succ n =>
    constructor
    · intro he
      choose a ha using fun x => ((D k (fiber π x)).zero_iff
        (onCycles π hr L (n+1) x z)).mp (congrFun he x)
      obtain ⟨b,hb⟩ := onto π (M := (pullback π).obj L) (n := n) a
      refine ⟨_,shift_mem (homogeneous π (L := L) b) le_rfl (by omega),fun x => ?_⟩
      change restricted π L (n+1) x ((totalCochains k π).d n L
        ((totalCochains k π).pack L n b n)) = _
      have hg := congrArg (fun c => restricted π L (n+1) x ((totalCochains k π).d n L c))
        ((totalCochains k π).pack_same n b)
      exact hg.trans ((restrict_d π x (L := L) b).trans
        ((congrArg ((D k _).d n _) (hb x)).trans (ha x)))
    · rintro ⟨y,_,he⟩
      funext x
      exact ((D k (fiber π x)).zero_iff (onCycles π hr L (n+1) x z)).mpr
        ⟨restricted π L n x (y n),(restrict_d π x (L := L) (y n)).symm.trans (he x)⟩

def embed (hr : 1 ≤ r) (L : System k X) (n : ℕ) :
    (complex k π L).E r (ind n) →ₗ[k] Fibres π L n :=
  ((complex k π L).N r (ind n)).liftQ (atFibres π hr L n)
    (fun z hz => (atFibres_zero π hr z).mpr hz)

lemma embed_cl (hr : 1 ≤ r) (z : (complex k π L).Z r (ind n)) :
    embed π hr L n ((complex k π L).cl r (ind n) z) = atFibres π hr L n z := rfl

theorem injective (hr : 1 ≤ r) (L : System k X) (n : ℕ) :
    Function.Injective (embed π hr L n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := Filtered.repr x
  exact (cl_zero z).mpr ((atFibres_zero π hr z).mp hx)

def firstColumn (L : System k X) (n : ℕ) :
    (complex k π L).E 1 (ind n) ≃ₗ[k] Fibres π L n :=
  LinearEquiv.ofBijective (embed π le_rfl L n) ⟨injective π le_rfl L n,by
    intro x
    obtain ⟨z,hz⟩ := atFibres_surj π L n x
    exact ⟨(complex k π L).cl 1 (ind n) z,hz⟩⟩

end Monodromy.Singular.Vertical
