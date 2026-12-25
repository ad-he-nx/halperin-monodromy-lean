module

public import ArbitraryMonodromy.DescendMean

@[expose] public section

/-! A scalar mean acts on cohomology by applying it separately to
the values on each singular simplex. No dimension bound on the
cohomology groups or cardinality bound on the indexing group is used. -/

noncomputable section
namespace Monodromy.Singular.LoopOps.Mean
open Finset Scalar
open LocalSystems.SimplexData (omitAt)
variable {k G : Type} [Field k] [Group G] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (m : Mean k G)

def each {A : Type} (x : G → A → k) : A → k := fun s => m.map (fun g => x g s)

lemma sum_smul (f : ℕ → G → k) (t : ℕ) :
    m.map (fun g => ∑ i ∈ range t, (-1:k)^i • f i g) =
      ∑ i ∈ range t, (-1:k)^i • m.map (f i) := by
  have e : (fun g => ∑ i ∈ range t, (-1:k)^i • f i g) = ∑ i ∈ range t, (-1:k)^i • f i := by
    funext g
    rw [Finset.sum_apply]
    rfl
  rw [e,map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

lemma diff (x : G → co k X n) : d (m.each x) = m.each (fun g => d (x g)) := by
  funext s
  rw [ordinaryD_apply]
  change _ = m.map (fun g => d (x g) s)
  simp_rw [d,ordinaryD_apply]
  exact (m.sum_smul (fun i g => x g (s.comp (onDelta (omitAt n i)))) (n+2)).symm

def cycles : (G → Z k X n) →ₗ[k] Z k X n where
  toFun x := ⟨m.each (fun g => (show co k X n from (x g).val)),by
    change d (m.each _) = 0
    rw [m.diff]
    have h (g : G) : d (show co k X n from (x g).val) = 0 := (x g).property
    funext s
    simp only [each,h,Pi.zero_apply,m.constant]⟩
  map_add' x y := Subtype.ext (funext fun s =>
    map_add m.map (fun g => (x g).val s) (fun g => (y g).val s))
  map_smul' c x := Subtype.ext (funext fun s => map_smul m.map c (fun g => (x g).val s))

lemma cycles_zero (x : G → Z k X n) (hx : ∀ g, cls (x g) = 0) : cls (m.cycles x) = 0 := by
  cases n with
  | zero =>
    have e : x = 0 := funext fun g =>
      (Singular.D k X).zero_injective _ ((hx g).trans (map_zero _).symm)
    rw [e,map_zero,map_zero]
  | succ n =>
    choose a ha using fun g => (Scalar.zero_iff (x g)).mp (hx g)
    refine (Scalar.zero_iff _).mpr ⟨m.each a,?_⟩
    rw [m.diff]
    exact congrArg (fun u : G → co k X (n+1) => m.each u) (funext ha)

def lift (k X : Type) [Field k] [TopologicalSpace X] (n : ℕ) :
    H k X n →ₗ[k] Z k X n :=
  (LinearMap.exists_rightInverse_of_surjective cls (LinearMap.range_eq_top.mpr
    ((Singular.D k X).onto n (L k X)))).choose

lemma lift_spec (x : H k X n) : cls (lift k X n x) = x :=
  LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective cls (LinearMap.range_eq_top.mpr
    ((Singular.D k X).onto n (L k X)))).choose_spec x

def onH : (G → H k X n) →ₗ[k] H k X n :=
  cls.comp (m.cycles.comp (LinearMap.pi fun g => (lift k X n).comp (LinearMap.proj g)))

lemma onH_cls (x : G → Z k X n) : m.onH (fun g => cls (x g)) = cls (m.cycles x) := by
  let y := fun g => lift k X n (cls (x g))
  change cls (m.cycles y) = _
  rw [←sub_eq_zero,←map_sub,←map_sub]
  exact m.cycles_zero _ (fun g => by rw [Pi.sub_apply,map_sub,lift_spec,sub_self])

lemma onH_map (f : C(X,Y)) (x : G → H k Y n) :
    mapH k f n (m.onH x) = m.onH (fun g => mapH k f n (x g)) := by
  choose z hz using fun g => (Singular.D k Y).onto n (L k Y) (x g)
  change ∀ g, cls (z g) = x g at hz
  rw [←funext hz,m.onH_cls]
  exact (m.onH_cls (fun g => Scalar.pull f (z g))).symm

lemma onH_const (x : H k X n) : m.onH (fun _ => x) = x := by
  obtain ⟨a,rfl⟩ := (Singular.D k X).onto n (L k X) x
  exact (m.onH_cls (fun _ => a)).trans
    (congrArg cls (Subtype.ext (funext fun s => m.constant (a.val s))))

lemma onH_shift (g : G) (x : G → H k X n) :
    m.onH (fun a => x (g*a)) = m.onH x :=
  congrArg cls (Subtype.ext (funext fun s => m.shift g (fun a => (lift k X n (x a)).val s)))

end Monodromy.Singular.LoopOps.Mean
