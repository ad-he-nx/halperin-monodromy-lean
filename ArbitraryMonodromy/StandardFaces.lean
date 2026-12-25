module

public import ArbitraryMonodromy.FilteredDiagram
public import ArbitraryMonodromy.ScalarRestriction

@[expose] public section

/-! The semisimplicial diagram of ordinary simplicial cochains on the ordered simplices. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

abbrev Vec (k : Type) (p n : ℕ) := Face n p → k

def dropFace (n i : ℕ) : Face n (n+1) :=
  OrderEmbedding.ofStrictMono (omitAt n i) (by
    intro a b hab
    simp only [Fin.lt_def,omit_val] at hab ⊢
    split_ifs <;> omega)

def frontFace (e : i+j=t) : Face i t :=
  OrderEmbedding.ofStrictMono (front e) (fun _ _ h => h)
def backFace (e : i+j=t) : Face j t :=
  OrderEmbedding.ofStrictMono (back e) (by
    intro a b hab
    simp only [Fin.lt_def,back_val] at hab ⊢
    omega)

abbrev geo (f : Face q p) := onDelta f.toOrderHom

lemma geo_id (p : ℕ) : geo (RelEmbedding.refl (· ≤ · : Fin (p+1) → Fin (p+1) → Prop)) = ContinuousMap.id (Delta p) :=
  onDelta_id p

lemma geo_trans (f : Face q p) (g : Face n q) :
    geo (g.trans f) = (geo f).comp (geo g) :=
  onDelta_comp f.toOrderHom g.toOrderHom

lemma geo_inj : Function.Injective (geo (p := p) (q := q)) := by
  intro f g h
  apply RelEmbedding.ext
  intro i
  have he := DFunLike.congr_fun h (StdSimplex.single i)
  change StdSimplex.map f _ = StdSimplex.map g _ at he
  rw [StdSimplex.map_single,StdSimplex.map_single] at he
  exact StdSimplex.single_injective he

def sample : Scalar.co k (Delta p) n →ₗ[k] Vec k p n where
  toFun x a := x (geo a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_surj : Function.Surjective (sample (p := p) (n := n) (k := k)) :=
  fun x => ⟨Function.extend geo x 0,funext fun a => geo_inj.extend_apply _ _ a⟩

def res (f : Face q p) : Vec k p n →ₗ[k] Vec k q n where
  toFun x a := x (a.trans f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def d : Vec k p n →ₗ[k] Vec k p (n+1) where
  toFun x a := ∑ r ∈ range (n+2), (-1:k)^r * x ((dropFace n r).trans a)
  map_add' x y := by funext a; simp [mul_add,sum_add_distrib]
  map_smul' r x := by
    funext a
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma d_apply (x : Vec k p n) (a : Face (n+1) p) :
    d x a = ∑ r ∈ range (n+2), (-1:k)^r * x ((dropFace n r).trans a) := rfl

lemma sample_d (x : Scalar.co k (Delta p) n) :
    sample (Scalar.d x) = d (sample x) := by
  funext a
  rw [show sample (Scalar.d x) a = ordinaryD (ModuleCat.of k k) (Delta p) n x (geo a) from rfl,
    ordinaryD_apply,d_apply]
  apply sum_congr rfl
  intro i _
  change (-1:k)^i * x ((geo a).comp (geo (dropFace n i))) =
    (-1:k)^i * x (geo ((dropFace n i).trans a))
  rw [geo_trans]

theorem dd (x : Vec k p n) : d (d x) = 0 := by
  obtain ⟨y,rfl⟩ := sample_surj x
  have hy : Scalar.d (Scalar.d y) = 0 := (D k (Delta p)).dd n (Scalar.L _ _) y
  rw [← sample_d,← sample_d,hy,map_zero]

def diagram (k : Type) [Field k] : Diagram k where
  obj p n := ModuleCat.of k (Vec k p n)
  d _ _ := d
  dd _ _ := dd
  unit _ := fun _ => 1
  closed p := by
    funext a
    change d (fun _ : Face 0 p => (1:k)) a = 0
    simp [d_apply,sum_range_succ]
  res f _ := res f
  res_id _ _ _ := rfl
  res_comp _ _ _ _ := rfl
  res_d _ _ _ := rfl
  res_unit _ := rfl

end Monodromy.PL.Standard

