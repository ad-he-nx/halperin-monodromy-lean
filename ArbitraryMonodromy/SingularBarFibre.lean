module

public import ArbitraryMonodromy.SingularBarDiskFree
public import ArbitraryMonodromy.SingularBarFree

@[expose] public section

/-! The fibre algebra is the image of the graded projection sending
all x-variables to zero. The y-variables generate it freely. -/

noncomputable section
namespace Monodromy.PL.Bar.Disk

variable (V : ℕ → ModuleCat.{0} ℚ) {n i j l : ℕ}

def project : (algebra V).GradedHom (algebra V) :=
  graded V _ (y V) (fun _ => 0)

lemma project_y (v : V i) : (project V).map _ (y V i v) = y V i v := rfl

lemma project_x (v : V i) : (project V).map _ (x V i v) = 0 :=
  graded_x V _ (y V) (fun _ => 0) v

lemma project_idem (a : (algebra V).obj i) :
    (project V).map i ((project V).map i a) = (project V).map i a := by
  apply graded_ext V ((project V).comp (project V)) (project V) _ _ _ a
  · intro j v
    exact project_y V v
  · intro j v
    change (project V).map _ ((project V).map _ _) = _
    rw [project_x,map_zero]

lemma project_d (a : (algebra V).obj i) :
    (project V).map (i+1) ((algebra V).d i a) = 0 := by
  induction i,a using induction V with
  | zero i => rw [map_zero,map_zero]
  | one => rw [DGA.closed,map_zero]
  | first i v => rw [dy,project_x]
  | second i v => rw [dx,map_zero]
  | add i a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | smul i c a ha => rw [map_smul,map_smul,ha,smul_zero]
  | mul i j l e a b ha hb =>
    subst l
    rw [DGA.leibniz,map_add,map_smul,DGA.GradedHom.map_mul,DGA.GradedHom.map_mul,
      ha,hb,LinearMap.map_zero₂,map_zero,smul_zero,add_zero]

def fixed (i : ℕ) := LinearMap.eqLocus ((project V).map i) LinearMap.id

def mul (i j l : ℕ) (e : i+j=l) :
    fixed V i →ₗ[ℚ] fixed V j →ₗ[ℚ] fixed V l :=
  LinearMap.mk₂ ℚ (fun a b => ⟨(algebra V).mul i j l e a.val b.val,
    by
      change (project V).map _ _ = _
      rw [DGA.GradedHom.map_mul]
      exact congrArg₂ (fun x y => (algebra V).mul i j l e x y) a.property b.property⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

def fibre : DGA ℚ where
  obj n := ModuleCat.of ℚ (fixed V n)
  d _ := 0
  dd _ _ := rfl
  unit := ⟨(algebra V).unit,(project V).map_unit⟩
  closed := rfl
  mul := mul V
  one_mul _ x := Subtype.ext ((algebra V).one_mul _ x.val)
  mul_one _ x := Subtype.ext ((algebra V).mul_one _ x.val)
  comm _ _ x y := Subtype.ext ((algebra V).comm _ _ x.val y.val)
  assoc _ _ _ x y z := Subtype.ext ((algebra V).assoc _ _ _ x.val y.val z.val)
  leibniz _ _ _ _ := by
    rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.map_zero₂,
      map_zero,smul_zero,add_zero]

def sectionMap : (fibre V).GradedHom (algebra V) where
  map i := (fixed V i).subtype
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

def descend : (algebra V).Hom (fibre V) where
  map i := ((project V).map i).codRestrict (fixed V i) (project_idem V)
  map_d _ a := Subtype.ext (project_d V a)
  map_unit := Subtype.ext (project V).map_unit
  map_mul i j l e a b := Subtype.ext ((project V).map_mul i j l e a b)

lemma section_descend (a : (algebra V).obj i) :
    (sectionMap V).map _ ((descend V).map _ a) = (project V).map _ a := rfl

lemma descend_section (a : (fibre V).obj i) :
    (descend V).map _ ((sectionMap V).map _ a) = a := Subtype.ext a.property

lemma descend_x (v : V i) : (descend V).map _ (x V i v) = 0 := Subtype.ext (project_x V v)

def generator (i : ℕ) : V i →ₗ[ℚ] (fibre V).obj (i+1) := ((descend V).map _).comp (y V i)

lemma section_generator (v : V i) :
    (sectionMap V).map _ (generator V i v) = y V i v := rfl

lemma fibre_unit_ne (A : DGA ℚ) (ha : A.unit ≠ 0) : (fibre V).unit ≠ 0 :=
  fun h => unit_ne V A ha (congrArg Subtype.val h)

def free : Free V (fibre V) where
  generator := generator V
  span U hu hg hm i a := by
    rw [← descend_section V a]
    generalize (sectionMap V).map i a = b
    clear a
    induction i,b using induction V with
    | zero i => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [DGA.Hom.map_unit]; exact hu
    | first i v => exact hg i v
    | second i v => rw [descend_x]; exact Submodule.zero_mem _
    | add i a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul i c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mul i j l e a b ha hb => rw [DGA.Hom.map_mul]; exact hm _ _ _ _ _ _ ha hb
  lift T g := ⟨(graded V T g (fun _ => 0)).comp (sectionMap V),fun _ _ => rfl⟩

end Monodromy.PL.Bar.Disk
