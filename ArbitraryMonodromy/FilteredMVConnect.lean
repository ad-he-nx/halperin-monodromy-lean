module

public import ArbitraryMonodromy.FilteredMVClasses

@[expose] public section

/-! Construction and exactness of the connecting homomorphism
on ordinary singular cohomology. -/

noncomputable section
namespace Monodromy.Singular.MV
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {n : ℕ}

def into {S : Set Y} {T : Set X} (f : ContinuousMap Y X) (h : Set.MapsTo f S T) :
    ContinuousMap S T :=
  ⟨fun x => ⟨f x,h x.property⟩,(f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

def interMap {S T : Set Y} (f : ContinuousMap Y X)
    (hu : Set.MapsTo f S U) (hv : Set.MapsTo f T V) :
    ContinuousMap (S ∩ T : Set Y) (U ∩ V : Set X) :=
  into f (fun _ hx => ⟨hu hx.1,hv hx.2⟩)

/-- The connecting homomorphism sends the class of a difference
to the class of the glued coboundaries. -/
def Connects (a : H k (U ∩ V : Set X) n) (b : H k X (n+1)) : Prop :=
  ∃ (y : both k U V n) (x : co k X (n+1)) (hy : d (Δ y) = 0) (hx : d x = 0),
    dPair y = ρ U V x ∧ cl (Δ y) hy = a ∧ cl x hx = b

namespace Connects
variable {a a' : H k (U ∩ V : Set X) n} {b b' : H k X (n+1)}

lemma add (h : Connects a b) (h' : Connects a' b') : Connects (a+a') (b+b') := by
  obtain ⟨y,x,hy,hx,e,rfl,rfl⟩ := h
  obtain ⟨z,w,hz,hw,f,rfl,rfl⟩ := h'
  refine ⟨y+z,x+w,by rw [map_add,map_add,hy,hz,add_zero],by rw [map_add,hx,hw,add_zero],
    by rw [map_add,e,f,map_add],?_,cl_add hx hw⟩
  rw [← cl_add hy hz]
  exact cl_congr (map_add _ _ _)

lemma sub (h : Connects a b) (h' : Connects a' b') : Connects (a-a') (b-b') := by
  obtain ⟨y,x,hy,hx,e,rfl,rfl⟩ := h
  obtain ⟨z,w,hz,hw,f,rfl,rfl⟩ := h'
  refine ⟨y-z,x-w,by rw [map_sub,map_sub,hy,hz,sub_self],by rw [map_sub,hx,hw,sub_self],
    by rw [map_sub,e,f,map_sub],?_,cl_sub hx hw⟩
  rw [← cl_sub hy hz]
  exact cl_congr (map_sub _ _ _)

lemma smul (h : Connects a b) (t : k) : Connects (t • a) (t • b) := by
  obtain ⟨y,x,hy,hx,e,rfl,rfl⟩ := h
  refine ⟨t • y,t • x,by rw [map_smul,map_smul,hy,smul_zero],by rw [map_smul,hx,smul_zero],
    by rw [map_smul,e,map_smul],?_,cl_smul t hx⟩
  rw [← cl_smul t hy]
  exact cl_congr (map_smul _ _ _)

lemma exists_image (h : Acyclic k U V) (a : H k (U ∩ V : Set X) n) :
    ∃ b, Connects a b := by
  obtain ⟨z,hz,rfl⟩ := rep a
  obtain ⟨y,rfl⟩ := Δ_surj z
  obtain ⟨x,hx,e⟩ := glue_closed h (dPair y) ((Δ_d y).trans hz) (square y)
  exact ⟨cl x hx,y,x,hz,hx,e.symm,rfl,rfl⟩

lemma eq_zero (h : Acyclic k U V) (c : Connects (U := U) (V := V) 0 b) : b = 0 := by
  obtain ⟨y,x,hy,hx,e,ha,rfl⟩ := c
  obtain ⟨z,hz,he,_⟩ := lift_boundary _ _ ha
  obtain ⟨w,hw⟩ := glue (y-z) (by rw [map_sub,he,sub_self])
  obtain ⟨v,hv,_⟩ := h (x-d w) (by rw [map_sub,hx,dd,sub_self])
    (by rw [map_sub,ρ_d,hw,map_sub,e,hz,sub_zero,sub_self])
  exact (cl_zero hx).mpr ⟨v+w,by rw [map_add,hv,sub_add_cancel]⟩

lemma unique (h : Acyclic k U V) (c : Connects a b) (c' : Connects a b') : b = b' := by
  have H := c.sub c'
  rw [sub_self] at H
  exact sub_eq_zero.mp (eq_zero h H)

end Connects

def connecting (h : Acyclic k U V) (n : ℕ) :
    H k (U ∩ V : Set X) n →ₗ[k] H k X (n+1) where
  toFun a := (Connects.exists_image h a).choose
  map_add' a b := Connects.unique h (Connects.exists_image h (a+b)).choose_spec
    ((Connects.exists_image h a).choose_spec.add (Connects.exists_image h b).choose_spec)
  map_smul' t a := Connects.unique h (Connects.exists_image h (t • a)).choose_spec
    ((Connects.exists_image h a).choose_spec.smul t)

lemma connects (h : Acyclic k U V) (a : H k (U ∩ V : Set X) n) :
    Connects a (connecting h n a) := (Connects.exists_image h a).choose_spec

lemma connecting_eq (h : Acyclic k U V) {a : H k (U ∩ V : Set X) n} {b : H k X (n+1)}
    (c : Connects a b) : connecting h n a = b :=
  Connects.unique h (connects h a) c

theorem exact_difference (h : Acyclic k U V) (n : ℕ) :
    Function.Exact (difference k U V n) (connecting h n) := by
  intro a
  constructor
  · intro ha
    have H := connects h a
    rw [ha] at H
    obtain ⟨y,x,hy,hx,e,rfl,hb⟩ := H
    obtain ⟨w,rfl⟩ := (cl_zero hx).mp hb
    have hz : dPair (y-ρ U V w) = 0 := by rw [map_sub,e,ρ_d,sub_self]
    refine ⟨clPair _ hz,?_⟩
    rw [← cl_Δ hz]
    exact cl_congr (by rw [map_sub,Δ_ρ,sub_zero])
  · rintro ⟨b,rfl⟩
    obtain ⟨y,hy,rfl⟩ := rep_pair b
    exact connecting_eq h ⟨y,0,by rw [← Δ_d,hy,map_zero],map_zero _,
      hy.trans (map_zero _).symm,cl_Δ hy,rfl⟩

theorem exact_connecting (h : Acyclic k U V) (n : ℕ) :
    Function.Exact (connecting h n) (restrictH k U V (n+1)) := by
  intro b
  constructor
  · intro hb
    obtain ⟨x,hx,rfl⟩ := rep b
    rw [← clPair_ρ _ _ hx] at hb
    obtain ⟨y,hy⟩ := (clPair_zero _).mp hb
    have hz : d (Δ y) = 0 := by rw [← Δ_d,hy,Δ_ρ]
    exact ⟨cl _ hz,connecting_eq h ⟨y,x,hz,hx,hy,rfl,rfl⟩⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨y,x,_,hx,he,_,hb⟩ := connects h a
    rw [← hb,← clPair_ρ _ _ hx]
    exact (clPair_zero _).mpr ⟨y,he⟩

end Monodromy.Singular.MV
