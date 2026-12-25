module

public import ArbitraryMonodromy.DescendLoopStage
public import ArbitraryMonodromy.DescendPathFibration
public import ArbitraryMonodromy.DescendReadEnd

@[expose] public section

/-! Composition of loops in continuous families. The homotopies used
for the unit and associativity use the same reparametrization for every
member of a family. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open scoped unitInterval
open CategoryTheory Path.Homotopy
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : X}

abbrev O (b : X) := Path b b

def mul (p q : C(Y,O b)) : C(Y,O b) :=
  ⟨fun y => (p y).trans (q y),Path.continuous_trans.comp (p.continuous.prodMk q.continuous)⟩

def par (p : C(Y,O b)) (f : I → I) (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    C(Y,O b) where
  toFun y := (p y).reparam f hf h0 h1
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : Y × I => p t.1 (f t.2)) by fun_prop)

def parHom (p : C(Y,O b)) (f : I → I) (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ContinuousMap.Homotopy p (par p f hf h0 h1) where
  toFun t := (Path.Homotopy.reparam (p t.2) f hf h0 h1).eval t.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    let z : Path (0:I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
    let g : C(I × I,I) := (Path.Homotopy.reparam z f hf h0 h1).toContinuousMap
    change Continuous fun t : (I × Y) × I => p t.1.2 (g (t.1.1,t.2))
    fun_prop
  map_zero_left _ := Path.Homotopy.eval_zero _
  map_one_left _ := Path.Homotopy.eval_one _

def post (p : O b) : C(O b,O b) := mul (ContinuousMap.id _) (ContinuousMap.const _ p)
def pre (p : O b) : C(O b,O b) := mul (ContinuousMap.const _ p) (ContinuousMap.id _)

lemma trans_refl (p : C(Y,O b)) :
    (mul p (ContinuousMap.const _ (Path.refl b))).Homotopic p := by
  let f := fun t => (⟨transReflReparamAux t,transReflReparamAux_mem_I t⟩ : I)
  let H := parHom p f (by unfold f; fun_prop) (Subtype.ext transReflReparamAux_zero)
    (Subtype.ext transReflReparamAux_one)
  exact ⟨H.symm.cast (ContinuousMap.ext fun t => (trans_refl_reparam (p t)).symm) rfl⟩

lemma refl_trans (p : C(Y,O b)) :
    (mul (ContinuousMap.const _ (Path.refl b)) p).Homotopic p := by
  let g : C(O b,O b) := ⟨Path.symm,Path.continuous_symm⟩
  have H := (ContinuousMap.Homotopic.refl g).comp (trans_refl (g.comp p))
  convert H using 1
  · ext t : 1
    change (Path.refl b).trans (p t) = ((p t).symm.trans (Path.refl b)).symm
    simp
  · ext t : 1
    exact (Path.symm_symm (p t)).symm

lemma assoc (p q r : C(Y,O b)) :
    (mul (mul p q) r).Homotopic (mul p (mul q r)) := by
  let f := fun t => (⟨transAssocReparamAux t,transAssocReparamAux_mem_I t⟩ : I)
  let H := parHom (mul p (mul q r)) f (by unfold f;fun_prop)
    (Subtype.ext transAssocReparamAux_zero) (Subtype.ext transAssocReparamAux_one)
  exact ⟨H.symm.cast (ContinuousMap.ext fun t => (trans_assoc_reparam (p t) (q t) (r t)).symm) rfl⟩

lemma pre_homotopic {p q : O b} (e : p.Homotopic q) : (pre p).Homotopic (pre q) := by
  obtain ⟨F⟩ := e
  have hc : Continuous F.eval := Path.continuous_uncurry_iff.mp F.continuous
  exact ⟨{
    toFun t := (F.eval t.1).trans t.2
    continuous_toFun := Path.continuous_trans.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    map_zero_left t := congrArg (·.trans t) F.eval_zero
    map_one_left t := congrArg (·.trans t) F.eval_one }⟩

lemma pre_trans (p q : O b) : (pre (p.trans q)).Homotopic ((pre p).comp (pre q)) :=
  assoc (ContinuousMap.const _ p) (ContinuousMap.const _ q) (ContinuousMap.id _)

lemma pre_refl (b : X) : (pre (Path.refl b)).Homotopic (ContinuousMap.id _) :=
  refl_trans (ContinuousMap.id _)

end Monodromy.Singular.LoopOps
