module

public import ArbitraryMonodromy.DescendRelativeRead

@[expose] public section

/-! The image of a projective averaging operator yields a row with constant coefficients. -/

noncomputable section
namespace Monodromy.Singular.Fib.RelativeRead
open LocalSystems LocalSystems.SimplexData CategoryTheory Bundle SerreLifting Filtered Finset

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} (h : SerreLifting π) {p m q : ℕ}

variable [PathConnectedSpace X] (b : X)

variable {V : ModuleCat k} (r : H k (fibre π b) q →ₗ[k] V)
    (inv : ∀ (g : FundamentalGroup X b) x, r ((h.condition k).move g.asHom q x) = r x)

def partialRead (p : ℕ) : (T k π).E 1 (p,q) →ₗ[k] (Simplex X p → V) :=
  LinearMap.pi fun s => r.comp ((LinearMap.proj s).comp (read h b k p q))

lemma partial_apply (x : (T k π).E 1 (p,q)) (s : Simplex X p) :
    partialRead h b r p x s = r (read h b k p q x s) := rfl

include inv in
lemma extendFace (s : Simplex X p) (f : Fin (m+1) →o Fin (p+1))
    (z : (T k π).Z 1 (m,q)) :
    ∃ u : Lift.AbsCycles π s (Scalar.L k X) q,
      Lift.RelExact (Lift.subC π s f (ModuleCat.of k k) (m+q)
        (Lift.observe π s (Scalar.L k X) (m+q) z.val) -
        Lift.baseCup π (s.comp (onDelta f)) (ModuleCat.of k k) rfl
          (Lift.subC π s f (ModuleCat.of k k) q u.val)) ∧
      partialRead h b r m ((T k π).cl 1 _ z) (s.comp (onDelta f)) =
        r (toBase h b k s q ((Lift.D k π s).toH q _ u)) := by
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
  · rw [partial_apply,read_apply,←hy]
    exact toBase_face h b r inv s f _

include inv in
theorem read_d (x : (T k π).E 1 (p,q)) (s : Simplex X (p+1)) :
    partialRead h b r (p+1) ((T k π).δ (firstRel p q) x) s =
      ∑ i ∈ range (p+2), (-1:k)^i • partialRead h b r p x (s.comp (onDelta (omitAt p i))) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  choose u hu hv using fun i => extendFace h b r inv s (omitAt p i) z
  have he := (h.shift k).extract_d s z u hu
  rw [partial_apply,read_apply,he,Lift.alternating,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,hv]
  rfl

def portion (P : Filtered.Hom (T k π) (T k π)) (E : H k (fibre π b) q →ₗ[k] H k (fibre π b) q)
    (nat : ∀ p x s, read h b k p q (P.onE 1 _ x) s = E (read h b k p q x s))
    (surj : Function.Surjective r) (ker : ∀ x, r x = 0 ↔ E x = 0)
    (proj : ∀ x, r (E x) = r x)
    (inv : ∀ (g : FundamentalGroup X b) x, r ((h.condition k).move g.asHom q x) = r x) :
    Portion π (constant X V) q P where
  read := partialRead h b r
  kernel p x := by
    constructor
    · intro hx
      apply read_inj h b k p q
      funext s
      rw [nat,map_zero]
      exact (ker _).mp (congrFun hx s)
    · intro hx
      funext s
      exact (ker (read h b k p q x s)).mpr (by rw [←nat,hx,map_zero];rfl)
  image p x := by
    rw [normalized_iff]
    constructor
    · rintro ⟨z,rfl⟩ s hs
      have hz := (read_normal h b (read h b k p q z)).mp ⟨z,rfl⟩
      exact (congrArg r (hz s hs)).trans (map_zero _)
    · intro hx
      obtain ⟨f,hf⟩ := LinearMap.exists_rightInverse_of_surjective r (LinearMap.range_eq_top.mpr surj)
      obtain ⟨z,hz⟩ := (read_normal h b (fun s => f (x s))).mpr
        (fun s hs => by rw [hx s hs];exact map_zero _)
      exact ⟨z,funext fun s => (congrArg r (congrFun hz s)).trans (LinearMap.congr_fun hf (x s))⟩
  chain p x := by
    funext s
    exact (ordinaryD_apply (V := V) (partialRead h b r p x) s).trans (read_d h b r inv x s).symm
  projection p x := by
    funext s
    exact (congrArg r (nat p x s)).trans (proj _)

end Monodromy.Singular.Fib.RelativeRead
