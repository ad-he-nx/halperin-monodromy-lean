module

public import ArbitraryMonodromy.StandardProduct
public import ArbitraryMonodromy.FilteredFormsProduct

@[expose] public section

/-! Compatible face cochains on singular simplices are ordinary singular cochains. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

variable {X : Type} [TopologicalSpace X]

def read (X : Type) [TopologicalSpace X] (n : ℕ) :
    (diagram k).forms X n ≃ₗ[k] Scalar.co k X n where
  toFun x s := x.val n s (RelEmbedding.refl (· ≤ ·))
  invFun x := ⟨fun _ s f => x (s.comp (geo f)),by
    intro p q f s
    funext g
    change x (s.comp (geo (g.trans f))) = x ((s.comp (geo f)).comp (geo g))
    rw [geo_trans]
    rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext p s f
    exact (congrFun (x.property f s) (RelEmbedding.refl (· ≤ ·))).symm
  right_inv x := by
    funext s
    change x (s.comp (geo (RelEmbedding.refl (· ≤ ·)))) = _
    rw [geo_id]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lookup (x : (diagram k).forms X n) (s : Simplex X p) (f : Face n p) :
    x.val p s f = read X n x (s.comp (geo f)) :=
  congrFun (x.property f s) (RelEmbedding.refl (· ≤ ·))

lemma read_d (x : (diagram k).forms X n) :
    read X (n+1) ((diagram k).D X n x) = Scalar.d (read X n x) := by
  funext s
  change d (x.val (n+1) s) (RelEmbedding.refl (· ≤ ·)) =
    ordinaryD (ModuleCat.of k k) X n (read X n x) s
  erw [d_apply,ordinaryD_apply]
  apply sum_congr rfl
  intro i _
  exact congrArg ((-1:k)^i * ·) (lookup x s (dropFace n i))

lemma read_cup (a : (diagram k).forms X i) (b : (diagram k).forms X j) :
    read X (i+j) ((product k).times X i j _ rfl a b) = cup rfl (read X i a) (read X j b) := by
  funext s
  rw [cup_apply]
  exact congrArg₂ (· * ·) (lookup a s (frontFace (show i+j=i+j from rfl)))
    (lookup b s (backFace (show i+j=i+j from rfl)))

def cycles (X : Type) [TopologicalSpace X] (n : ℕ) :
    (diagram k).Z X n ≃ₗ[k] Scalar.Z k X n :=
  LinearEquiv.ofBijective
    (((read X n).toLinearMap.comp ((diagram k).Z X n).subtype).codRestrict _ (by
      intro x
      change Scalar.d (read X n x.val) = 0
      erw [← read_d,show (diagram k).D X n x.val = 0 from x.property,map_zero]))
    ⟨by
      intro x y h
      apply Subtype.ext
      exact (read X n).injective (congrArg Subtype.val h), by
      intro z
      obtain ⟨x,hx⟩ := (read (k := k) X n).surjective z.val
      have hz : (diagram k).D X n x = 0 := by
        apply (read X (n+1)).injective
        rw [read_d,hx,map_zero]
        exact z.property
      exact ⟨⟨x,hz⟩,Subtype.ext hx⟩⟩

end Monodromy.PL.Standard

