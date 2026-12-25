module

public import ArbitraryMonodromy.DescendRationalFirst

@[expose] public section

/-! Mapping iterated cubical loops, with a criterion for obtaining
isomorphisms after rationalization. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open scoped unitInterval Topology TensorProduct
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    {x : X} {N : Type}

def push (p : ↥(GenLoop N X x)) : ↥(GenLoop N Y (f x)) :=
  ⟨f.comp p.val,fun y hy => congrArg f (p.property y hy)⟩

lemma push_homotopic (p q : ↥(GenLoop N X x)) (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (push f p) (push f q) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨f.comp H.toContinuousMap, fun y => congrArg f (H.map_zero_left y),
    fun y => congrArg f (H.map_one_left y)⟩, fun t _ hy => congrArg f (H.eq_fst t hy)⟩⟩

lemma push_trans [DecidableEq N] (i : N) (p q : ↥(GenLoop N X x)) :
    push f (GenLoop.transAt i p q) = GenLoop.transAt i (push f p) (push f q) := by
  apply GenLoop.ext
  intro y
  change f ((GenLoop.transAt i p q) y) = _
  simp only [GenLoop.transAt,GenLoop.coe_copy,apply_ite f]
  split <;> rfl

def higher (x : X) (N : Type) [DecidableEq N] [Nonempty N] :
    HomotopyGroup N X x →* HomotopyGroup N Y (f x) where
  toFun := Quotient.map (push f) (push_homotopic f)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    let i := Classical.arbitrary N
    exact (congrArg (Quotient.map (push f) (push_homotopic f))
      (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans
      ((congrArg Quotient.mk' (push_trans f i q p)).trans
        (HomotopyGroup.mul_spec (i := i) (p := push f p) (q := push f q)).symm)

theorem higher_injective [DecidableEq N] [Nonempty N]
    (h : ∀ p q : ↥(GenLoop N X x), GenLoop.Homotopic (push f p) (push f q) →
      GenLoop.Homotopic p q) : Function.Injective (higher f x N) := by
  rintro ⟨p⟩ ⟨q⟩ he
  exact Quotient.sound (h p q (Quotient.exact he))

theorem higher_surjective [DecidableEq N] [Nonempty N]
    (h : ∀ q : ↥(GenLoop N Y (f x)), ∃ p : ↥(GenLoop N X x), push f p = q) :
    Function.Surjective (higher f x N) := by
  rintro ⟨q⟩
  obtain ⟨p,rfl⟩ := h q
  exact ⟨⟦p⟧,rfl⟩

def rationalEquiv {i : ℕ} (h : Function.Bijective (higher f x (Fin (i+2)))) :
    rationalGroup x i ≃ₗ[ℚ] rationalGroup (f x) i :=
  LinearEquiv.baseChange ℤ ℚ _ _
    (LinearEquiv.ofBijective (MonoidHom.toAdditive (higher f x (Fin (i+2)))).toIntLinearMap h)

end Monodromy.Singular.Hurewicz
