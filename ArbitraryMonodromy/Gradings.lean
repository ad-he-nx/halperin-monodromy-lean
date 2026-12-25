module

public import ArbitraryMonodromy.Return

@[expose] public section

/-! Compatibility with the homogeneous subspaces and shifted maps. -/

noncomputable section
namespace Monodromy.Transfer
open Module Filter
universe u v w z a b
variable {k : Type u} [Field k] {ι : Type v} {l : Filter ι}
    {L : ι → Type w} [∀ i, Field (L i)] {S : Scalars k l L}
    {A : Type a} [CommRing A] [Algebra k A]
    {B : ι → Type b} [∀ i, CommRing (B i)] [∀ i, Algebra (L i) (B i)]
    {β : Type z} [Fintype β]

variable {V : ℤ → Submodule k A} {W : ∀ i, ℤ → Submodule (L i) (B i)}
    {δ : β → ℤ}
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

def Adapted (b : Basis β k A) (δ : β → ℤ) (V : ℤ → Submodule k A) : Prop :=
  ∀ d, V d = Submodule.span k (Set.range fun j : {i // δ i = d} => b j.val)

def Shift (V : ℤ → Submodule k A) (s : ℤ) (f : A →ₗ[k] A) : Prop :=
  ∀ d, ∀ x ∈ V d, f x ∈ V (d-s)

namespace Adapted
variable {b : Basis β k A} (h : Adapted b δ V)
include h

omit [Fintype β] in
lemma self (i : β) : b i ∈ V (δ i) := by
  rw [h]
  exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩

lemma coords (d : ℤ) (x : A) :
    x ∈ V d ↔ ∀ i, δ i ≠ d → b.equivFun x i = 0 := by
  classical
  constructor
  · rw [h]
    intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have ne : j.val ≠ i := fun e => hi (e ▸ j.property)
      simp [Basis.equivFun_self, ne]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, Pi.smul_apply, hx, smul_zero]
  · intro hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases he : δ i = d
    · exact Submodule.smul_mem _ _ (he ▸ h.self i)
    · have h0 : b.repr x i = 0 := hx i he
      simp [h0]

omit [Fintype β] in
lemma shift {s : ℤ} {f : End₀} (hs : ∀ j, f (b j) ∈ V (δ j - s)) :
    Shift V s f := by
  intro d x hx
  rw [h d] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    simpa only [j.property] using hs j.val
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Adapted

structure Compatible (M : Frame S A B β) (δ : β → ℤ)
    (V : ℤ → Submodule k A) (W : ∀ i, ℤ → Submodule (L i) (B i)) : Prop where
  src : Adapted M.src δ V
  tgt : ∀ i, Adapted (M.tgt i) δ (W i)
  mul : ∀ x y, ∀ᶠ i in l, M.red i (x*y) = M.red i x * M.red i y

namespace Compatible
variable {M : Frame S A B β} (C : Compatible M δ V W)
include C

lemma red {x : A} {d : ℤ} (hx : x ∈ V d) (i : ι) : M.red i x ∈ W i d := by
  apply ((C.tgt i).coords _ _).mpr
  intro j hj
  rw [M.coord, (C.src.coords _ _).mp hx j hj, S.zero]

lemma back (r : S.Return) {d : ℤ} {x : ∀ i, B i} (hx : ∀ᶠ i in l, x i ∈ W i d) :
    M.back r x ∈ V d := by
  apply (C.src.coords _ _).mpr
  intro j hj
  rw [M.back_coord, ← map_zero r.get]
  apply r.agrees
  filter_upwards [hx] with i hi
  exact ((C.tgt i).coords _ _).mp hi j hj

lemma lin {s : ℤ} {f : End₀} (hs : Shift V s f) : ∀ i, Shift (W i) s (M.lin i f) := by
  intro i
  apply (C.tgt i).shift
  intro j
  rw [Frame.lin, Basis.constr_basis]
  exact C.red (hs _ _ (C.src.self j)) i

end Compatible
end Monodromy.Transfer
