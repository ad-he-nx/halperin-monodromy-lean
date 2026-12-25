module

public import ArbitraryMonodromy.DescendFilteredSingular
public import ArbitraryMonodromy.SingularHMap
public import ArbitraryMonodromy.FilteredCollapse

@[expose] public section

/-! Vertical simplices and actual restriction to every fibre. The
restriction of cochains to all fibres is surjective, with kernel F¹.
The splitting used here is only a splitting of the graded vector spaces. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

abbrev fiber (x : X) := {y : Y // π y = x}

def inc (x : X) : ContinuousMap (fiber π x) Y := ⟨Subtype.val,continuous_subtypeVal⟩

lemma factors_const {σ : Simplex X n} : Factors σ 0 ↔
    ∀ p : Delta n, σ p = σ (first n) := by
  constructor
  · rintro ⟨τ,f,rfl⟩ p
    have := (inferInstance : Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
    exact congrArg τ (this.elim _ _)
  · intro h
    exact ⟨ContinuousMap.const _ (σ (first n)),⟨fun _ => 0,fun _ _ _ => le_rfl⟩,
      ContinuousMap.ext h⟩

lemma factor_inc (x : X) (σ : Simplex (fiber π x) n) :
    Factors (π.comp ((inc π x).comp σ)) 0 :=
  factors_const.mpr fun p => (σ p).property.trans (σ (first n)).property.symm

def liftSimplex (σ : Simplex Y n) (h : Factors (π.comp σ) 0) :
    Simplex (fiber π (π (σ (first n)))) n :=
  ⟨fun p => ⟨σ p,factors_const.mp h p⟩,σ.continuous.subtype_mk _⟩

lemma one_iff (z : Cochains M n) : z ∈ filtration π 1 n M ↔
    ∀ x : X, pre (inc π x) M n z = 0 := by
  constructor
  · intro h x
    exact funext fun σ => h _ 0 (by decide) (factor_inc π x σ)
  · intro h σ m hm hf
    have : m = 0 := by omega
    subst m
    exact congrFun (h (π (σ (first n)))) (liftSimplex π σ hf)

def incl (n : ℕ) (u : Σ x : X, Simplex (fiber π x) n) : Simplex Y n :=
  (inc π u.1).comp u.2

lemma incl_injective (n : ℕ) : Function.Injective (incl π n) := by
  rintro ⟨x,σ⟩ ⟨y,τ⟩ eq
  have he (p : Delta n) : (σ p).val = (τ p).val := DFunLike.congr_fun eq p
  have : x = y := (σ (first n)).property.symm.trans
    ((congrArg π (he (first n))).trans (τ (first n)).property)
  subst y
  have : σ = τ := ContinuousMap.ext fun p => Subtype.ext (he p)
  rw [this]

lemma extend {I J : Type*} {V : J → Type*} [∀ j, Zero (V j)] (f : I → J)
    (inj : Function.Injective f) (z : ∀ i, V (f i)) :
    ∃ c : ∀ j, V j, ∀ i, c (f i) = z i := by
  classical
  have all (j : J) : ∃ c : V j, ∀ (i : I) (h : f i = j), h ▸ z i = c := by
    by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      refine ⟨z i,fun a e => ?_⟩
      obtain rfl := inj e
      rfl
    · exact ⟨0,fun i e => (h ⟨i,e⟩).elim⟩
  choose c hc using all
  exact ⟨c,fun i => (hc (f i) i rfl).symm⟩

theorem onto (z : ∀ x, Cochains ((pullback (inc π x)).obj M) n) :
    ∃ c : Cochains M n, ∀ x, pre (inc π x) M n c = z x := by
  obtain ⟨c,hc⟩ := extend (V := fun σ : Simplex Y n => ↥(M.obj ⟨σ (first n)⟩))
    (incl π n) (incl_injective π n) (fun u => z u.1 u.2)
  exact ⟨c,fun x => funext fun σ => hc ⟨x,σ⟩⟩

end Monodromy.Singular.Vertical
