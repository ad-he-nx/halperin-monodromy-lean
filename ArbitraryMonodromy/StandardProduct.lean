module

public import ArbitraryMonodromy.StandardContract

@[expose] public section

/-! Alexander–Whitney multiplication on the standard cochain diagram. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

def mul (e : i+j=t) : Vec k p i →ₗ[k] Vec k p j →ₗ[k] Vec k p t where
  toFun x := {
    toFun y a := x ((frontFace e).trans a) * y ((backFace e).trans a)
    map_add' _ _ := funext fun _ => mul_add _ _ _
    map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
  }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _

def cup {X : Type} [TopologicalSpace X] (e : i+j=t) :
    Scalar.co k X i →ₗ[k] Scalar.co k X j →ₗ[k] Scalar.co k X t :=
  (Singular.D k X).cup (scalarPair k X) _ _ _ e

lemma cup_apply {X : Type} [TopologicalSpace X] (e : i+j=t)
    (x : Scalar.co k X i) (y : Scalar.co k X j) (s : Simplex X t) :
    cup e x y s = x (s.comp (geo (frontFace e))) * y (s.comp (geo (backFace e))) := rfl

lemma sample_mul (e : i+j=t) (x : Scalar.co k (Delta p) i) (y : Scalar.co k (Delta p) j) :
    sample (cup e x y) = mul e (sample x) (sample y) := by
  funext a
  change cup e x y (geo a) = x (geo ((frontFace e).trans a)) * y (geo ((backFace e).trans a))
  rw [cup_apply,geo_trans,geo_trans]

lemma leibniz (x : Vec k p i) (y : Vec k p j) :
    d (mul rfl x y) = mul (show i+1+j = i+j+1 by omega) (d x) y +
      (-1:k)^i • mul (show i+(j+1) = i+j+1 by omega) x (d y) := by
  obtain ⟨a,rfl⟩ := sample_surj x
  obtain ⟨b,rfl⟩ := sample_surj y
  have he : Scalar.d (cup rfl a b) =
      cup (show i+1+j = i+j+1 by omega) (Scalar.d a) b +
        (-1:k)^i • cup (show i+(j+1) = i+j+1 by omega) a (Scalar.d b) :=
    (Singular.data k (Delta p)).leibniz (scalarPair k _) rfl a b
  rw [← sample_mul,← sample_d,← sample_d,← sample_d,← sample_mul,← sample_mul,
    he,map_add,map_smul]

def product (k : Type) [Field k] : (diagram k).Product where
  mul _ _ _ _ e := mul e
  unit _ := funext fun _ => one_mul (1:k)
  natural _ _ _ _ _ _ _ := rfl
  leibniz _ _ _ := leibniz

end Monodromy.PL.Standard

