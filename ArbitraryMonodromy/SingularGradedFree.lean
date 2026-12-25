module

public import ArbitraryMonodromy.SingularGraded

@[expose] public section

/-! Underlying graded algebra of the minimal model.
Every linear assignment of the generators extends multiplicatively. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (B T : DGA k) {n m i : ℕ}

lemma dual_unit (h : B.unit ≠ 0) : ∃ f : B.obj 0 →ₗ[k] k, f B.unit = 1 := by
  let L := LinearMap.toSpanSingleton k _ B.unit
  have he : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact (smul_eq_zero.mp (show c • B.unit = 0 from hc)).resolve_right h
  obtain ⟨f,hf⟩ := L.exists_leftInverse_of_injective he
  refine ⟨f,?_⟩
  have := DFunLike.congr_fun hf (1:k)
  simpa only [LinearMap.comp_apply,L,LinearMap.toSpanSingleton_apply,one_smul,
    LinearMap.id_apply] using this

namespace Minimal
variable (h : B.unit ≠ 0)

def baseMap : ∀ i, B.seed.obj i →ₗ[k] T.obj i
  | 0 => (LinearMap.toSpanSingleton k _ T.unit).comp
      ((B.dual_unit h).choose.comp (B.seedMap.map 0))
  | _+1 => 0

lemma baseMap_unit : baseMap B T h 0 B.seed.unit = T.unit := by
  rw [baseMap,LinearMap.comp_apply,LinearMap.comp_apply,Hom.map_unit,
    (B.dual_unit h).choose_spec,LinearMap.toSpanSingleton_apply,one_smul]

def seedHom : B.seed.GradedHom T where
  map := baseMap B T h
  map_unit := baseMap_unit B T h
  map_mul i j l e x y := by
    cases i with
    | zero =>
      have el : l = j := by omega
      subst el
      obtain ⟨c,rfl⟩ := B.seed_reduced.degreeZero x
      rw [LinearMap.map_smul₂,B.seed.one_mul,map_smul,map_smul,baseMap_unit,
        LinearMap.map_smul₂,T.one_mul]
    | succ i =>
      rw [B.seed_pos (by omega) x,LinearMap.map_zero₂,map_zero,map_zero,LinearMap.map_zero₂]

variable (g : ∀ n : ℕ, (generators B n).V →ₗ[k] T.obj (n+2))

def stageMap : ∀ n, (model B n).GradedHom T
  | 0 => seedHom B T h
  | n+1 => (stageMap n).extend (generators B n) (g n)

lemma stageMap_edge (x : (model B n).obj i) :
    (stageMap B T h g (n+1)).map i ((edge B n).map i x) = (stageMap B T h g n).map i x := rfl

lemma stageMap_between (e : n ≤ m) (x : (model B n).obj i) :
    (stageMap B T h g m).map i ((between B e).map i x) = (stageMap B T h g n).map i x := by
  induction m,e using Nat.le_induction with
  | base => rw [between_self]
  | succ m e ih => rw [between_step B e,stageMap_edge,ih]

def realize : (limit B).GradedHom T where
  map i := (stageMap B T h g i).map i
  map_unit := (stageMap B T h g 0).map_unit
  map_mul i j l e x y := by
    change (stageMap B T h g l).map l ((model B l).mul i j l e
      ((between B (by omega : i ≤ l)).map i x) ((between B (by omega : j ≤ l)).map j y)) = _
    erw [GradedHom.map_mul,stageMap_between,stageMap_between]
    rfl

lemma realize_inclusion (x : (model B n).obj i) :
    (realize B T h g).map i ((inclusion B n).map i x) = (stageMap B T h g n).map i x := by
  change (stageMap B T h g i).map i (put B n i x) = _
  rw [← stageMap_between B T h g (le_max_left i n)]
  change (stageMap B T h g (max i n)).map i (view B _ (put B n i x)) = _
  rw [view_put B _ (le_max_right i n),stageMap_between]

lemma realize_generator (v : (generators B n).V) :
    (realize B T h g).map (n+2) (generator B n v) = g n v :=
  realize_inclusion B T h g (n := n+1) (i := n+2) ((generators B n).generator v)

include h in
theorem free : ∃ f : (limit B).GradedHom T,
    ∀ n v, f.map (n+2) (generator B n v) = g n v :=
  ⟨realize B T h g,fun _ => realize_generator B T h g⟩

end Minimal
end Monodromy.PL.DGA
