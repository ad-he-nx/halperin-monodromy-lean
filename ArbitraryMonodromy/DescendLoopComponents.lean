module

public import ArbitraryMonodromy.DescendPieces

@[expose] public section

/-! Loop classes label the path components of the loop space.
Translation by a loop carries the component of the constant loop
onto the corresponding component up to homotopy. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open CategoryTheory Scalar
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}

def tag (u : O b) : FundamentalGroup X b :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)

lemma tag_trans (u v : O b) : tag (u.trans v) = tag v * tag u := rfl
lemma tag_one (b : X) : tag (Path.refl b) = 1 := rfl

lemma tag_eq (u v : O b) : tag u = tag v ↔ u.Homotopic v :=
  ⟨fun h => Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h),
    fun h => congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)⟩

lemma tag_path (u v : O b) (p : Joined u v) : tag u = tag v := by
  obtain ⟨p⟩ := p
  apply (tag_eq u v).mpr
  exact ⟨{
    toFun t := p t.1 t.2
    continuous_toFun := Path.continuous_uncurry_iff.mpr p.continuous
    map_zero_left t := congrArg (fun q : O b => q t) p.source
    map_one_left t := congrArg (fun q : O b => q t) p.target
    prop' t x hx := by
      rcases hx with rfl|hx
      · exact (p t).source.trans u.source.symm
      · obtain rfl : x = 1 := hx
        exact (p t).target.trans u.target.symm }⟩

lemma tag_joined (u v : O b) (e : tag u = tag v) : Joined u v := by
  obtain ⟨F⟩ := (tag_eq u v).mp e
  exact ⟨⟨⟨F.eval,Path.continuous_uncurry_iff.mp F.continuous⟩,F.eval_zero,F.eval_one⟩⟩

abbrev K (b : X) := Pieces.part tag (1 : FundamentalGroup X b)

lemma mem_K (u : O b) : u ∈ K b ↔ Joined (Path.refl b) u :=
  ⟨fun h => tag_joined _ _ (show tag u = 1 from h).symm,fun h => (tag_path _ _ h).symm⟩

lemma K_eq (b : X) : K b = pathComponent (Path.refl b) := Set.ext mem_K

instance (b : X) : PathConnectedSpace (K b) := by
  rw [K_eq]
  exact isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

def rep (g : FundamentalGroup X b) : O b :=
  (Path.Homotopic.Quotient.mk_surjective g.toPath).choose

lemma tag_rep (g : FundamentalGroup X b) : tag (rep g) = g :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk_surjective g.toPath).choose_spec

def shift (g : FundamentalGroup X b) := pre (rep g)

lemma shift_tag (g : FundamentalGroup X b) (u : O b) : tag (shift g u) = tag u * g := by
  change tag ((rep g).trans u) = _
  rw [tag_trans,tag_rep]

lemma shift_comp (g h : FundamentalGroup X b) :
    ((shift h).comp (shift g)).Homotopic (shift (g*h)) :=
  (pre_trans (rep h) (rep g)).symm.trans (pre_homotopic ((tag_eq _ _).mp
    (by rw [tag_trans,tag_rep,tag_rep,tag_rep])))

lemma shift_id (b : X) : (shift (1 : FundamentalGroup X b)).Homotopic (ContinuousMap.id _) :=
  (pre_homotopic ((tag_eq _ _).mp (tag_rep _))).trans (pre_refl b)

def op (k : Type) [Field k] (n : ℕ) (g : FundamentalGroup X b) :=
  mapH k (shift g) n

lemma op_mul (g h : FundamentalGroup X b) (x : H k (O b) n) :
    op k n g (op k n h x) = op k n (g*h) x := by
  unfold op mapH
  rw [← LinearMap.comp_apply,← induce_comp,induce_homotopic _ (shift_comp g h)]

lemma op_one (x : H k (O b) n) : op k n 1 x = x := by
  rw [op,mapH,induce_homotopic _ (shift_id b),induce_id,LinearMap.id_apply]

lemma detect (x : H k (O b) n)
    (hx : ∀ g : FundamentalGroup X b, mapH k (inc (K b)) n (op k n g x) = 0) : x = 0 := by
  apply Pieces.separate tag tag_path
  intro g
  let V := Pieces.part tag g
  let a : C(V,K b) := ⟨fun u => ⟨shift g⁻¹ u.val,by
    change tag (shift g⁻¹ u.val) = 1
    rw [shift_tag,show tag u.val = g from u.property,mul_inv_cancel]⟩,by fun_prop⟩
  have he := congrArg (mapH k a n) (hx g)
  rw [map_zero,mapH,mapH,← LinearMap.comp_apply,←induce_comp] at he
  change mapH k ((shift g⁻¹).comp (inc V)) n (op k n g x) = 0 at he
  rw [mapH,induce_comp,LinearMap.comp_apply] at he
  change mapH k (inc V) n (op k n g⁻¹ (op k n g x)) = 0 at he
  rwa [op_mul,inv_mul_cancel,op_one] at he

lemma vanish (h : Subsingleton (H k (K b) n)) : Subsingleton (H k (O b) n) :=
  ⟨fun x y => sub_eq_zero.mp (detect (x-y) (fun _ => h.elim _ _))⟩

end Monodromy.Singular.LoopOps
