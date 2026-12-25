module

public import ArbitraryMonodromy.CochainData

@[expose] public section

/-! Cosimplicial data for the local cup product. A pullback in this
notation is precomposition of a cochain with a simplex operator. -/
namespace Monodromy.LocalSystems
open CategoryTheory
universe u v w

structure SimplexData (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] where
  C : ℕ → (System k X ⥤ ModuleCat.{w} k)
  additive : ∀ n, (C n).Additive
  pull : ∀ (L : System k X) {m n : ℕ}, (Fin (m+1) →o Fin (n+1)) →
    (C m).obj L →ₗ[k] (C n).obj L
  pull_comp : ∀ L {l m n : ℕ} (f : Fin (l+1) →o Fin (m+1)) (g : Fin (m+1) →o Fin (n+1)) x,
    pull L g (pull L f x) = pull L (g.comp f) x
  pull_id : ∀ L n (x : (C n).obj L), pull L (OrderHom.id : Fin (n+1) →o Fin (n+1)) x = x
  pull_natural : ∀ {L M} (h : L ⟶ M) {m n : ℕ} (f : Fin (m+1) →o Fin (n+1)) x,
    pull M f (((C m).map h).hom x) = ((C n).map h).hom (pull L f x)
  mul : ∀ {L M N} (_ : Pair L M N) (n : ℕ),
    (C n).obj L →ₗ[k] (C n).obj M →ₗ[k] (C n).obj N
  pull_mul : ∀ {L M N} (c : Pair L M N) {m n : ℕ} (f : Fin (m+1) →o Fin (n+1)) x y,
    pull N f (mul c m x y) = mul c n (pull L f x) (pull M f y)
  mul_natural : ∀ {L M N L' M' N'} {c : Pair L M N} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'}, Square c d f g h →
    ∀ n x y, ((C n).map h).hom (mul c n x y) =
      mul d n (((C n).map f).hom x) (((C n).map g).hom y)
  sectionC : ∀ (n : ℕ) {L}, Global L → (C n).obj L
  pull_section : ∀ {L} {m n : ℕ} (f : Fin (m+1) →o Fin (n+1)) (u : Global L),
    pull L f (sectionC m u) = sectionC n u
  natural : ∀ n {L M} (f : L ⟶ M) u, sectionC n (Global.map f u) = ((C n).map f).hom (sectionC n u)
  left_unit : ∀ {L M N} (c : Pair L M N) n u x,
    mul c n (sectionC n u) x = ((C n).map (c.left u)).hom x
  right_unit : ∀ {L M N} (c : Pair L M N) n x v,
    mul c n x (sectionC n v) = ((C n).map (c.right v)).hom x

end Monodromy.LocalSystems
