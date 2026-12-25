module

public import ArbitraryMonodromy.FilteredMayerVietoris

@[expose] public section

/-! Ordinary cohomology classes and their restriction maps
in the Mayer–Vietoris sequence. -/

noncomputable section
namespace Monodromy.Singular.MV
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {n : ℕ}

def cl (x : co k X n) (h : d x = 0) : H k X n :=
  (D k X).toH _ (constant X (ModuleCat.of k k)) ⟨x,h⟩

lemma rep (a : H k X n) : ∃ (x : co k X n) (h : d x = 0), cl x h = a := by
  obtain ⟨x,rfl⟩ := (D k X).onto _ (constant X (ModuleCat.of k k)) a
  exact ⟨x.val,x.property,rfl⟩

lemma cl_congr {x y : co k X n} {hx : d x = 0} {hy : d y = 0}
    (e : x = y) : cl x hx = cl y hy := by subst y; rfl

lemma cl_zero {x : co k X (n+1)} (hx : d x = 0) :
    cl x hx = 0 ↔ ∃ z, d z = x :=
  (D k X).zero_iff (L := constant X (ModuleCat.of k k)) ⟨x,hx⟩

lemma cl_zero_deg {x : co k X 0} {hx : d x = 0} (e : cl x hx = 0) : x = 0 :=
  congrArg Subtype.val
    ((D k X).zero_injective (constant X (ModuleCat.of k k)) (a₁ := ⟨x,hx⟩) (a₂ := 0)
     (e.trans (map_zero _).symm))

lemma cl_add {x y : co k X n} (hx : d x = 0) (hy : d y = 0) :
    cl (x+y) (by rw [map_add,hx,hy,add_zero]) = cl x hx + cl y hy :=
  map_add ((D k X).toH _ (constant X (ModuleCat.of k k))) ⟨x,hx⟩ ⟨y,hy⟩

lemma cl_sub {x y : co k X n} (hx : d x = 0) (hy : d y = 0) :
    cl (x-y) (by rw [map_sub,hx,hy,sub_self]) = cl x hx - cl y hy :=
  map_sub ((D k X).toH _ (constant X (ModuleCat.of k k))) ⟨x,hx⟩ ⟨y,hy⟩

lemma cl_smul {x : co k X n} (t : k) (hx : d x = 0) :
    cl (t • x) (by rw [map_smul,hx,smul_zero]) = t • cl x hx :=
  map_smul ((D k X).toH _ (constant X (ModuleCat.of k k))) t ⟨x,hx⟩

lemma cl_res (f : ContinuousMap Y X) {x : co k X n} (hx : d x = 0) :
    cl (res f x) (by rw [← res_d,hx,map_zero]) = mapH k f n (cl x hx) := rfl

abbrev pairH (k : Type u) [Field k] (U V : Set X) (n : ℕ) := H k U n × H k V n

def restrictH (k : Type u) [Field k] (U V : Set X) (n : ℕ) :
    H k X n →ₗ[k] pairH k U V n :=
  (mapH k (inc U) n).prod (mapH k (inc V) n)

def difference (k : Type u) [Field k] (U V : Set X) (n : ℕ) :
    pairH k U V n →ₗ[k] H k (U ∩ V : Set X) n :=
  (mapH k (left U V) n).comp (LinearMap.fst k _ _) -
    (mapH k (right U V) n).comp (LinearMap.snd k _ _)

lemma difference_apply (b : pairH k U V n) : difference k U V n b =
    mapH k (left U V) n b.1 - mapH k (right U V) n b.2 := rfl

lemma dPair_left {y : both k U V n} (hy : dPair y = 0) : d y.1 = 0 :=
  congrArg Prod.fst hy

lemma dPair_right {y : both k U V n} (hy : dPair y = 0) : d y.2 = 0 :=
  congrArg Prod.snd hy

def clPair (y : both k U V n) (hy : dPair y = 0) : pairH k U V n :=
  (cl y.1 (dPair_left hy),cl y.2 (dPair_right hy))

lemma rep_pair (b : pairH k U V n) :
    ∃ (y : both k U V n) (hy : dPair y = 0), clPair y hy = b := by
  obtain ⟨v,hv,he⟩ := rep b.1
  obtain ⟨w,hw,hf⟩ := rep b.2
  exact ⟨(v,w),Prod.ext hv hw,Prod.ext he hf⟩

lemma clPair_congr {x y : both k U V n} {hx : dPair x = 0} {hy : dPair y = 0}
    (e : x = y) : clPair x hx = clPair y hy := by subst y; rfl

lemma clPair_zero {y : both k U V (n+1)} (hy : dPair y = 0) :
    clPair y hy = 0 ↔ ∃ z, dPair z = y := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := (cl_zero (dPair_left hy)).mp (congrArg Prod.fst e)
    obtain ⟨b,hb⟩ := (cl_zero (dPair_right hy)).mp (congrArg Prod.snd e)
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨z,rfl⟩
    exact Prod.ext ((cl_zero (dPair_left hy)).mpr ⟨z.1,rfl⟩)
      ((cl_zero (dPair_right hy)).mpr ⟨z.2,rfl⟩)

lemma clPair_ρ (U V : Set X) {x : co k X n} (hx : d x = 0) :
    clPair (ρ U V x) (by rw [← ρ_d,hx,map_zero]) = restrictH k U V n (cl x hx) := rfl

lemma cl_Δ {y : both k U V n} (hy : dPair y = 0) :
    cl (Δ y) (by rw [← Δ_d,hy,map_zero]) = difference k U V n (clPair y hy) :=
  cl_sub (x := res (left U V) y.1) (y := res (right U V) y.2) (by rw [← res_d,dPair_left hy,map_zero])
    (by rw [← res_d,dPair_right hy,map_zero])

lemma clPair_sub {y z : both k U V n} (hy : dPair y = 0) (hz : dPair z = 0) :
    clPair (y-z) (by rw [map_sub,hy,hz,sub_self]) = clPair y hy - clPair z hz :=
  Prod.ext (cl_sub (dPair_left hy) (dPair_left hz)) (cl_sub (dPair_right hy) (dPair_right hz))

lemma lift_boundary (z : co k (U ∩ V : Set X) n) (hz : d z = 0) (h : cl z hz = 0) :
    ∃ (y : both k U V n) (hy : dPair y = 0), Δ y = z ∧ clPair y hy = 0 := by
  cases n with
  | zero =>
    exact ⟨0,map_zero _,(map_zero _).trans (cl_zero_deg h).symm,rfl⟩
  | succ n =>
    obtain ⟨w,rfl⟩ := (cl_zero hz).mp h
    obtain ⟨y,rfl⟩ := Δ_surj w
    exact ⟨dPair y,square y,Δ_d y,(clPair_zero _).mpr ⟨y,rfl⟩⟩

theorem exact_restrict (h : Acyclic k U V) (n : ℕ) :
    Function.Exact (restrictH k U V n) (difference k U V n) := by
  intro b
  constructor
  · intro hb
    obtain ⟨y,hy,rfl⟩ := rep_pair b
    rw [← cl_Δ hy] at hb
    obtain ⟨v,hv,he,he'⟩ := lift_boundary _ _ hb
    have hc : dPair (y-v) = 0 := by rw [map_sub,hy,hv,sub_self]
    obtain ⟨x,hx,e⟩ := glue_closed h (y-v) (by rw [map_sub,he,sub_self]) hc
    refine ⟨cl x hx,?_⟩
    rw [← clPair_ρ U V hx]
    have eq : clPair (ρ U V x) (by rw [e,hc]) = clPair (y-v) hc := clPair_congr e
    rw [eq,clPair_sub hy hv,he',sub_zero]
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,rfl⟩ := rep a
    rw [← clPair_ρ _ _ hx,← cl_Δ]
    exact (cl_congr (hy := map_zero _) (Δ_ρ _ _ _)).trans (map_zero _)

end Monodromy.Singular.MV
