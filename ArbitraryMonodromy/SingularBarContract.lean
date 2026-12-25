module

public import ArbitraryMonodromy.SingularBarFibre
public import ArbitraryMonodromy.SingularBarPolynomial

@[expose] public section

/-! A contraction of the disk algebra. The polynomial map sends y to
t y and x to t x + dt y. In particular a primitive of a product of two
elements of the augmentation ideal still belongs to that ideal. -/

noncomputable section
namespace Monodromy.PL.Bar.Disk

variable (V : ℕ → ModuleCat.{0} ℚ) {n i j l : ℕ}

def homotopy : (algebra V).Hom (Cylinder.cone (algebra V)).A :=
  lift V _ (fun i => (Cylinder.P (algebra V) 0).comp (y V i))

lemma H_y (v : V i) :
    (homotopy V).map _ (y V i v) = Cylinder.P (algebra V) 0 (y V i v) := rfl

lemma H_x (v : V i) :
    (homotopy V).map _ (x V i v) =
      Cylinder.P (algebra V) 0 (x V i v) + Cylinder.Q (algebra V) 0 (y V i v) := by
  rw [← dy,DGA.Hom.map_d]
  change Cylinder.d _ _ (Cylinder.P _ _ _) = _
  rw [Cylinder.d_P,Nat.cast_zero,zero_add,one_smul]

lemma H_ends (u : (algebra V).obj i) :
    (Cylinder.cone (algebra V)).res.map i ((homotopy V).map i u) = u :=
  hom_ext V ((Cylinder.cone (algebra V)).res.comp (homotopy V)) (DGA.Hom.id _)
    (fun _ _ => Cylinder.ev_P _ 0 _) i u

def h (n : ℕ) : (algebra V).obj (n+1) →ₗ[ℚ] (algebra V).obj n :=
  let c := Cylinder.cone (algebra V)
  (c.res.map n).comp ((c.contract.h n).comp ((homotopy V).map (n+1)))

lemma contraction (u : (algebra V).obj (n+1)) :
    (algebra V).d n (h V n u) + h V (n+1) ((algebra V).d (n+1) u) = u := by
  let c := Cylinder.cone (algebra V)
  change (algebra V).d n (c.res.map n (c.contract.h n ((homotopy V).map _ u))) +
    c.res.map _ (c.contract.h _ ((homotopy V).map _ ((algebra V).d _ u))) = u
  rw [← c.res.map_d,(homotopy V).map_d,← map_add,c.contract.succ]
  exact H_ends V u

lemma exact (u : (algebra V).obj (n+1)) (hu : (algebra V).d _ u = 0) :
    (algebra V).d n (h V n u) = u := by
  have he := contraction V u
  rwa [hu,map_zero,add_zero] at he

def whole : Family (algebra V) := fun _ => ⊤

def ideal : Family (algebra V) := fun i => LinearMap.ker ((descend V).map i)

lemma ideal_x (v : V i) : x V i v ∈ ideal V (i+2) := descend_x V v

lemma ideal_sub (a : (algebra V).obj i) : a - (project V).map i a ∈ ideal V i := by
  change (descend V).map _ (a - _) = 0
  rw [map_sub,← section_descend,descend_section,sub_self]

lemma whole_mul {U W : Family (algebra V)} : Product U W (whole V) :=
  fun _ _ _ _ _ _ _ _ => Submodule.mem_top

lemma ideal_left {U : Family (algebra V)} : Product (ideal V) U (ideal V) := by
  intro i j n e a b ha _
  change (descend V).map _ a = 0 at ha
  change (descend V).map _ _ = 0
  rw [DGA.Hom.map_mul,ha,LinearMap.map_zero₂]

lemma ideal_right {U : Family (algebra V)} : Product U (ideal V) (ideal V) := by
  intro i j n e a b _ hb
  change (descend V).map _ b = 0 at hb
  change (descend V).map _ _ = 0
  rw [DGA.Hom.map_mul,hb,map_zero]

lemma all_terms (a : Cylinder.Space (algebra V) i) :
    a ∈ Terms.sub (whole V) (whole V) i := by
  induction a using Cylinder.induction (algebra V) with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | atom s a =>
    apply Submodule.subset_span
    refine ⟨s,a,?_,rfl⟩
    cases s <;> exact Submodule.mem_top

lemma ideal_terms_sub (a : (algebra V).obj i) :
    (homotopy V).map i (a - (project V).map i a) ∈ Terms.sub (ideal V) (whole V) i := by
  induction i,a using induction V with
  | zero i => rw [map_zero,sub_zero,map_zero]; exact Submodule.zero_mem _
  | one => rw [DGA.GradedHom.map_unit,sub_self,map_zero]; exact Submodule.zero_mem _
  | first i v => rw [project_y,sub_self,map_zero]; exact Submodule.zero_mem _
  | second i v =>
    rw [project_x,sub_zero,H_x]
    exact Submodule.add_mem _ (Terms.term _ (ideal_x V v)) (Terms.form _ Submodule.mem_top)
  | add i a b ha hb =>
    rw [map_add,add_sub_add_comm,map_add]
    exact Submodule.add_mem _ ha hb
  | smul i c a ha =>
    rw [map_smul,← smul_sub,map_smul]
    exact Submodule.smul_mem _ _ ha
  | mul i j l e a b ha hb =>
    let m := (algebra V).mul i j l e
    have he : m a b - (project V).map l (m a b) =
        m (a - (project V).map _ a) b + m ((project V).map _ a) (b - (project V).map _ b) := by
      unfold m
      rw [DGA.GradedHom.map_mul,LinearMap.map_sub₂,map_sub]
      abel
    rw [he,map_add,(homotopy V).map_mul,(homotopy V).map_mul]
    exact Submodule.add_mem _
      (Terms.product (ideal_left V) (whole_mul V) (whole_mul V) e ha (all_terms V _))
      (Terms.product (ideal_right V) (whole_mul V) (whole_mul V) e (all_terms V _) hb)

lemma ideal_terms {a : (algebra V).obj i} (ha : a ∈ ideal V i) :
    (homotopy V).map i a ∈ Terms.sub (ideal V) (whole V) i := by
  have he := ideal_terms_sub V a
  change (descend V).map _ a = 0 at ha
  rwa [← section_descend,ha,map_zero,sub_zero] at he

lemma h_ideal (e : i+j=n+1) {a : (algebra V).obj i} {b : (algebra V).obj j}
    (ha : a ∈ ideal V i) (hb : b ∈ ideal V j) :
    h V n ((algebra V).mul i j (n+1) e a b) ∈ ideal V n := by
  have he : (homotopy V).map _ ((algebra V).mul i j (n+1) e a b) ∈
      Terms.sub (ideal V) (ideal V) (n+1) := by
    rw [DGA.Hom.map_mul]
    exact Terms.product (ideal_left V) (ideal_left V) (ideal_right V) e
      (ideal_terms V ha) (ideal_terms V hb)
  exact Terms.integrate he

end Monodromy.PL.Bar.Disk
