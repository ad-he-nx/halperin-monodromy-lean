module

public import ArbitraryMonodromy.DescendPortion

@[expose] public section

/-! First-page evaluation with a path to the chosen base point. -/

noncomputable section
namespace Monodromy.Singular.Fib.RelativeRead
open LocalSystems LocalSystems.SimplexData CategoryTheory Bundle SerreLifting Filtered Finset

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} (h : SerreLifting π) {p m q : ℕ}

variable [PathConnectedSpace X] (b : X)

def toBase (k : Type) [Field k] (s : Simplex X p) (q : ℕ) :
    Lift.H π s (ModuleCat.of k k) q ≃ₗ[k] H k (fibre π b) q :=
  ((h.agreement k).equiv s _ q).symm.trans
    ((LinearEquiv.ofBijective _ (h.simplex (ModuleCat.of k k) s (first p) q)).trans
      ((h.condition k).move (LocalSystems.path b ⟨s (first p)⟩).inv q))

lemma toBase_restrict (s : Simplex X p) (q : ℕ) (u : H k (Over π s) q) :
    toBase h b k s q (Lift.restrict π s _ q u) =
      (h.condition k).move (LocalSystems.path b ⟨s (first p)⟩).inv q
        (mapH k (incl π s (first p) rfl) q u) := by
  change toBase h b k s q ((h.agreement k).equiv s _ q u) = _
  rw [toBase,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma toBase_face {V : ModuleCat k} (r : H k (fibre π b) q →ₗ[k] V)
    (inv : ∀ (g : FundamentalGroup X b) x, r ((h.condition k).move g.asHom q x) = r x)
    (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : Lift.H π s (ModuleCat.of k k) q) :
    r (toBase h b k (s.comp (onDelta f)) q (Lift.subH π s f _ q u)) = r (toBase h b k s q u) := by
  obtain ⟨a,rfl⟩ := (h.lift _ s q).surjective u
  rw [Lift.restrict_subH,toBase_restrict,toBase_restrict]
  let g := onDelta f
  let i := incl π (s.comp g) (first m) rfl
  let R := restrictAlong π s g
  have he : mapH k i q (mapH k R q a) = mapH k (incl π s (g (first m)) rfl) q a :=
    (LinearMap.congr_fun (induce_comp _ R i q) a).symm
  let u := edge s (first p) (g (first m))
  let z := mapH k (incl π s (first p) rfl) q a
  let α := LocalSystems.path b ⟨s (first p)⟩
  let β := LocalSystems.path b ⟨s (g (first m))⟩
  have e := inv (loop b u) ((h.condition k).move α.inv q z)
  have f' : α.inv ≫ (loop b u).asHom = u ≫ β.inv := by simp [loop,α,β]
  rw [← (h.condition k).move_comp,f',(h.condition k).move_comp] at e
  have ee : (h.condition k).move u q z = mapH k (incl π s (g (first m)) rfl) q a :=
    move_edge (h.condition k) s _ _ q a
  rw [ee] at e
  exact (congrArg (fun x => r ((h.condition k).move β.inv q x)) he).trans e

def read (k : Type) [Field k] (p q : ℕ) :
    (T k π).E 1 (p,q) →ₗ[k] (Simplex X p → H k (fibre π b) q) :=
  LinearMap.pi fun s => (toBase h b k s q).toLinearMap.comp
    ((h.shift k).extract (Scalar.L k X) s q)

lemma read_apply (z : (T k π).E 1 (p,q)) (s : Simplex X p) :
    read h b k p q z s = toBase h b k s q ((h.shift k).extract (Scalar.L k X) s q z) := rfl

lemma read_cell (z : (T k π).E 1 (p,q)) (c : Cell X p) :
    read h b k p q z c.val = toBase h b k c.val q ((h.shift k).equiv c (Scalar.L k X) q
      (block π (Scalar.L k X) p q c z)) := by
  rw [read_apply,Lift.Shift.extract_cell]

lemma read_inj (k : Type) [Field k] (p q : ℕ) :
    Function.Injective (read h b k p q) := by
  intro x y he
  apply (firstEquiv π (Scalar.L k X) p q).injective
  funext c
  have H := congrFun he c.val
  rw [read_cell,read_cell] at H
  exact ((h.shift k).equiv c (Scalar.L k X) q).injective ((toBase h b k c.val q).injective H)

lemma read_normal (x : Simplex X p → H k (fibre π b) q) :
    (∃ z, read h b k p q z = x) ↔ ∀ s, ¬ExactDim s p → x s = 0 := by
  constructor
  · rintro ⟨z,rfl⟩ s hs
    rw [read_apply,Lift.Shift.extract_deg _ hs,map_zero]
  · intro hx
    let L := Scalar.L k X
    obtain ⟨z,hz⟩ := block_surjective π L p q (fun c =>
      ((h.shift k).equiv c L q).symm ((toBase h b k c.val q).symm (x c.val)))
    refine ⟨z,funext fun s => ?_⟩
    by_cases hs : ExactDim s p
    · have he := read_cell h b (k := k) (p := p) (q := q) z ⟨s,hs⟩
      rw [hz,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
      exact he
    · rw [read_apply,Lift.Shift.extract_deg _ hs,map_zero,hx s hs]

end Monodromy.Singular.Fib.RelativeRead
