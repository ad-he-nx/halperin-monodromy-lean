module

public import ArbitraryMonodromy.DescendOverEnd

@[expose] public section

/-! Naturality of first-page evaluation under maps of the total space
over the identity of the base. This includes arbitrary linear combinations. -/

noncomputable section
namespace Monodromy.Singular.Fib.OverEnd
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered SerreLifting Finset RelativeRead
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {n p q : ℕ} (F : OverEnd π) (h : SerreLifting π)

lemma extract_action (s : Simplex X p) (x : (T k π).E 1 (p,q))
    (y : H k (Over π s) q) (e : (h.shift k).extract (Scalar.L k X) s q x =
      Lift.restrict π s (ModuleCat.of k k) q y) :
    (h.shift k).extract (Scalar.L k X) s q ((F.action k).onE 1 _ x) =
      Lift.restrict π s (ModuleCat.of k k) q (mapH k (F.top s) q y) := by
  let V := ModuleCat.of k k
  let L := Scalar.L k X
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨t,rfl⟩ := (D k _).onto q (constant _ V) y
  let u := Lift.restrictCycles π s V q t
  let v := Lift.restrictCycles π s V q (Scalar.pull (F.top s) t)
  have he := ((h.shift k).extract_spec s z u).mp e
  let w : (T k π).Z 1 (p,q) := ⟨_,(F.action k).map_Z _ _ z⟩
  apply ((h.shift k).extract_spec s w v).mpr
  let a : Lift π s (p+q) → k := Lift.Shift.observed s z
  let c : Lift π s q → k := u.val
  change Lift.RelExact (V := V)
    ((a ∘ F.push) - Lift.baseCup π s V rfl (c ∘ F.push))
  rw [F.inflate_push]
  exact F.exact_push (x := a - Lift.baseCup π s V rfl c) he

lemma read_action [PathConnectedSpace X] (b : X) (x : (T k π).E 1 (p,q)) (s : Simplex X p) :
    RelativeRead.read h b k p q ((F.action k).onE 1 _ x) s =
      mapH k (F.vert b) q (RelativeRead.read h b k p q x s) := by
  obtain ⟨y,e⟩ := (h.lift (ModuleCat.of k k) s q).surjective
    ((h.shift k).extract (Scalar.L k X) s q x)
  rw [RelativeRead.read_apply,RelativeRead.read_apply,F.extract_action h s x y e.symm,
    ←e,RelativeRead.toBase_restrict,RelativeRead.toBase_restrict,F.act_restrict,F.move]

variable {ι : Type} [Fintype ι] (g : ι → OverEnd π)

def sum (c : k) : Filtered.Hom (T k π) (T k π) where
  map := c • ∑ i, ((g i).action k).map
  comm x := by
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,Filtered.Hom.comm]
  filt {p n x} hx := by
    rw [LinearMap.smul_apply,LinearMap.sum_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => ((g i).action k).filt hx))

lemma sum_onE (c : k) (r : ℤ) (i : Index) (x : (T k π).E r i) :
    (sum g c).onE r i x = c • ∑ j, ((g j).action k).onE r i x := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  simp only [Filtered.Hom.onE_cl,←map_sum,←map_smul]
  apply congrArg ((T k π).cl r i)
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact (LinearMap.smul_apply _ _ _).trans (congrArg (c • ·) (LinearMap.sum_apply _ _ _))

lemma read_sum [PathConnectedSpace X] (b : X) (c : k)
    (x : (T k π).E 1 (p,q)) (s : Simplex X p) :
    RelativeRead.read h b k p q ((sum g c).onE 1 _ x) s =
      (c • ∑ i, mapH k ((g i).vert b) q) (RelativeRead.read h b k p q x s) := by
  simp only [sum_onE,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,read_action,
    LinearMap.smul_apply,LinearMap.sum_apply]

end Monodromy.Singular.Fib.OverEnd
