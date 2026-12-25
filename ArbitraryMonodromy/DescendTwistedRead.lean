module

public import ArbitraryMonodromy.DescendRationalFirst

@[expose] public section

/-! First-page differential with the transport factors retained.
This also applies to disconnected fibres with infinitely many components. -/

noncomputable section
namespace Monodromy.Singular.Fib.RelativeRead
open LocalSystems LocalSystems.SimplexData CategoryTheory Fib.Bundle SerreLifting Filtered Finset

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} (h : SerreLifting π) {p m q : ℕ}

variable [PathConnectedSpace X] (b : X)

def turn (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1)) :=
  loop b (edge s (first p) (onDelta f (first m)))

lemma face_transport (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (u : Lift.H π s (ModuleCat.of k k) q) :
    (h.condition k).move (turn b s f).asHom q (toBase h b k s q u) =
      toBase h b k (s.comp (onDelta f)) q (Lift.subH π s f _ q u) := by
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
  have f' : α.inv ≫ (loop b u).asHom = u ≫ β.inv := by simp [loop,α,β]
  have ee : (h.condition k).move u q z = mapH k (incl π s (g (first m)) rfl) q a :=
    move_edge (h.condition k) s _ _ q a
  change (h.condition k).move (loop b u).asHom q ((h.condition k).move α.inv q z) =
    (h.condition k).move β.inv q (mapH k i q (mapH k R q a))
  rw [←(h.condition k).move_comp,f',(h.condition k).move_comp,ee,he]

lemma extendTransport (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (z : (T k π).Z 1 (m,q)) :
    ∃ u : Lift.AbsCycles π s (Scalar.L k X) q,
      Lift.RelExact (Lift.subC π s f (ModuleCat.of k k) (m+q)
        (Lift.observe π s (Scalar.L k X) (m+q) z.val) -
        Lift.baseCup π (s.comp (onDelta f)) (ModuleCat.of k k) rfl
          (Lift.subC π s f (ModuleCat.of k k) q u.val)) ∧
      ((h.condition k).move (turn b s f).asHom q).symm
        (read h b k m q ((T k π).cl 1 _ z) (s.comp (onDelta f))) =
        toBase h b k s q ((Lift.D k π s).toH q _ u) := by
  let L := Scalar.L k X
  let V := ModuleCat.of k k
  obtain ⟨y,hy⟩ := (h.sub_bijective s f V q).surjective
    ((h.shift k).extract L (s.comp (onDelta f)) q ((T k π).cl 1 _ z))
  obtain ⟨u,rfl⟩ := (Lift.D k π s).onto q _ y
  refine ⟨u,?_,?_⟩
  · have H := ((h.shift k).extract_spec (s.comp (onDelta f)) z
      (Lift.subCycles π s f V q u)).mp hy.symm
    erw [← Lift.observed_sub (π := π) s L f z.val (m+q)]
    exact H
  · rw [read_apply,←hy,←face_transport,LinearEquiv.symm_apply_apply]

theorem twisted (x : (T k π).E 1 (p,q)) (s : Simplex X (p+1)) :
    read h b k (p+1) q ((T k π).δ (firstRel p q) x) s =
      ∑ i ∈ range (p+2), (-1:k)^i •
        ((h.condition k).move (turn b s (omitAt p i)).asHom q).symm
          (read h b k p q x (s.comp (onDelta (omitAt p i)))) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  choose u hu hv using fun i => extendTransport h b s (omitAt p i) z
  have he := (h.shift k).extract_d s z u hu
  rw [read_apply,he,Lift.alternating,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,hv]
  rfl

end Monodromy.Singular.Fib.RelativeRead
