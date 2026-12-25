module

public import ArbitraryMonodromy.SingularInduction

@[expose] public section

/-! A semisimplicial homotopy inverse to the inclusion of the fibre over
a test space with a contraction stationary at the chosen point. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open Semi
open scoped unitInterval
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {T : Type} [TopologicalSpace T]
    {π : C(Y,X)} (h : SerreLifting π) (g : C(T,X)) {t : T} (c : Contraction t)
    {n : ℕ}

def contract (π : C(Y,X)) : Problem π (singular (Over π g)) where
  initial := ofContinuous ⟨fun y => y.val.2, by fun_prop⟩
  base := {
    run := fun {_} (a : Simplex (Over π g) _) =>
      ⟨fun p => g (c.run (p.1,(a p.2).val.1)),by fun_prop⟩
    face _ _ _ _ := rfl
  }
  covers := by
    intro n a y
    change Simplex (Over π g) n at a
    change π (a y).val.2 = g (c.run (0,(a y).val.1))
    rw [c.start]
    exact (a y).property

def ambient : Family (singular (Over π g)) (Over π g) where
  run := fun {_} (a : Simplex (Over π g) _) => {
    toFun p := ⟨(c.run (p.1,(a p.2).val.1),((contract g c π).solution h).run a p),
      (contract g c π).solution_proj h a p.1 p.2⟩
  }
  face a i s y := Subtype.ext (Prod.ext rfl (((contract g c π).solution h).face a i s y))

lemma ambient_base (a : Simplex (Over π g) n) (s : I) (y : Delta n) :
    (((h.ambient g c).run a) (s,y)).val.1 = c.run (s,(a y).val.1) := rfl

lemma ambient_start (a : Simplex (Over π g) n) (y : Delta n) :
    ((h.ambient g c).run a) (0,y) = a y :=
  Subtype.ext (Prod.ext (c.start _) ((contract g c π).solution_start h a y))

def retract : Semi.Map (singular (Over π g)) (singular (fibre π (g t))) where
  app := fun {_} (a : Simplex (Over π g) _) => {
    toFun y := ⟨(((h.ambient g c).run a) (1,y)).val.2, by
      exact ((((h.ambient g c).run a) (1,y)).property).trans (congrArg g (c.stop _))⟩
  }
  face a i := ContinuousMap.ext fun y => Subtype.ext
    (congrArg (fun z : Over π g => z.val.2) ((h.ambient g c).face a i 1 y))

lemma ambient_stop (a : Simplex (Over π g) n) (y : Delta n) :
    ((h.ambient g c).run a) (1,y) =
      incl π g t rfl ((show Simplex (fibre π (g t)) n from (h.retract g c).app a) y) :=
  Subtype.ext (Prod.ext (c.stop _) rfl)

def inFibre : Family (singular (fibre π (g t))) (fibre π (g t)) where
  run := fun {_} (a : Simplex (fibre π (g t)) _) => {
    toFun p := ⟨(((h.ambient g c).run ((incl π g t rfl).comp a)) p).val.2, by
      exact ((((h.ambient g c).run ((incl π g t rfl).comp a)) p).property).trans
        (congrArg g (c.fixed p.1))⟩
  }
  face a i s y := Subtype.ext (congrArg (fun z : Over π g => z.val.2)
    ((h.ambient g c).face ((incl π g t rfl).comp a) i s y))

def leftPrism : PrismData (ident (singular (fibre π (g t))))
    ((h.retract g c).comp (ofContinuous (incl π g t rfl))) :=
  (h.inFibre g c).prismOf _ _ (fun x y =>
    Subtype.ext (congrArg (fun z : Over π g => z.val.2)
      (h.ambient_start g c ((incl π g t rfl).comp x) y))) (fun _ _ => rfl)

def rightPrism : PrismData (ident (singular (Over π g)))
    ((ofContinuous (incl π g t rfl)).comp (h.retract g c)) :=
  (h.ambient g c).prismOf _ _ (fun x y => h.ambient_start g c x y)
    (fun x y => h.ambient_stop g c x y)

include h in
theorem bijective (V : ModuleCat.{u} k) (t : T) (r : Contraction t) (n : ℕ) :
    Function.Bijective (induce V (incl π g t rfl) n) :=
  (classicalTheory _ V).bijective (classicalTheory _ V)
    (h.leftPrism g r) (h.rightPrism g r) n

include h in
theorem condition (k : Type u) [Field k] : Condition k π where
  line g t := h.bijective g (ModuleCat.of k k) t (Contraction.interval t)
  square g t n := (h.bijective g (ModuleCat.of k k) t (Contraction.square t) n).2

include h in
theorem simplex (V : ModuleCat.{u} k) {p : ℕ} (s : Simplex X p) (t : Delta p) (n : ℕ) :
    Function.Bijective (induce V (incl π s t rfl) n) :=
  h.bijective s V t (Contraction.simplex t) n

end Monodromy.Singular.Fib.SerreLifting
