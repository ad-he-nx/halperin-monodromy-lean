module

public import ArbitraryMonodromy.DescendEckmann

@[expose] public section

/-! Loop spaces are unaffected by passage to the path component of
the basepoint. This identification preserves concatenation and induces
an isomorphism of fundamental groups. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : X} {c : Y}

lemma central_of_homeo (e : O b ≃ₜ O c)
    (ht : ∀ p q, e (p.trans q) = (e p).trans (e q)) (hc : Central c) : Central b := by
  intro p
  have H := (ContinuousMap.Homotopic.refl e.symm.toContinuousMap).comp
    ((hc (e p)).comp (ContinuousMap.Homotopic.refl e.toContinuousMap))
  convert H using 1
  · exact ContinuousMap.ext fun q => (e.symm_apply_apply (p.trans q)).symm.trans
      (congrArg e.symm (ht p q))
  · exact ContinuousMap.ext fun q => (e.symm_apply_apply (q.trans p)).symm.trans
      (congrArg e.symm (ht q p))

def loopCongr (e : X ≃ₜ Y) (b : X) : O b ≃ₜ O (e b) where
  toFun p := p.map e.continuous
  invFun q := (q.map e.symm.continuous).cast (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm
  left_inv p := Path.ext (funext fun t => e.symm_apply_apply (p t))
  right_inv q := Path.ext (funext fun t => e.apply_symm_apply (q t))
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : O b × I => e (t.1 t.2)) by fun_prop)
  continuous_invFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : O (e b) × I => e.symm (t.1 t.2)) by fun_prop)

lemma central_congr (e : X ≃ₜ Y) (b : X) (hc : Central (e b)) : Central b :=
  central_of_homeo (loopCongr e b) (fun p q => Path.map_trans p q e.continuous) hc

def root (b : X) : pathComponent b := ⟨b,Joined.refl b⟩

lemma loop_mem (p : O b) (t : I) : p t ∈ pathComponent b := by
  exact ⟨⟨⟨fun u => p (u*t),p.continuous.comp (Continuous.subtype_mk (show Continuous (fun u : I => (u:ℝ)*(t:ℝ)) from continuous_subtypeVal.mul continuous_const) _)⟩,by simp,by simp⟩⟩

def loopsComponent (b : X) : O (root b) ≃ₜ O b where
  toFun p := p.map continuous_subtypeVal
  invFun q := {
    toFun t := ⟨q t,loop_mem q t⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : O (root b) × I => (t.1 t.2).val) by fun_prop)
  continuous_invFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : O b × I => (⟨t.1 t.2,loop_mem t.1 t.2⟩ : pathComponent b)) by fun_prop)

lemma central_component (hc : Central b) : Central (root b) :=
  central_of_homeo (loopsComponent b) (fun p q => Path.map_trans p q continuous_subtypeVal) hc

lemma joined_equiv (e : X ≃ₜ Y) (p q : X) : Joined p q ↔ Joined (e p) (e q) :=
  ⟨fun h => h.map e.continuous,fun h => by simpa using h.map e.symm.continuous⟩

def componentGroup (b : X) : FundamentalGroup (pathComponent b) (root b) ≃* FundamentalGroup X b := by
  let f : FundamentalGroup (pathComponent b) (root b) →* FundamentalGroup X b :=
    FundamentalGroup.map (Scalar.inc (pathComponent b)) (root b)
  have he (p : O (root b)) : f (tag p) = tag (loopsComponent b p) := rfl
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro g h e
    rw [←tag_rep g,←tag_rep h] at e ⊢
    rw [he,he] at e
    exact tag_path _ _ ((joined_equiv (loopsComponent b) _ _).mpr (tag_joined _ _ e))
  · intro g
    obtain ⟨p,hp⟩ := (loopsComponent b).surjective (rep g)
    exact ⟨tag p,by rw [he,hp,tag_rep]⟩

def K_component (b : X) : K (root b) ≃ₜ K b :=
  (loopsComponent b).subtype fun p => (mem_K p).trans
    ((joined_equiv (loopsComponent b) _ _).trans (mem_K _).symm)

end Monodromy.Singular.LoopOps
