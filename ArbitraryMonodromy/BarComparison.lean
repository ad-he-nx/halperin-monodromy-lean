module

public import ArbitraryMonodromy.BarLocalModule

/-! Fibre comparison for a path model. The two sides of the comparison
are acyclic on global sections. The local argument recovers the
cohomology of the fibre and respects the product. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

variable {T : Shape} {M : DGA ℚ}
namespace Extension

variable (E : Extension M) (I : Frame E.F) (f : M.Hom S.forms) {a : S.obj p} {b : S.obj q}

variable (π : T.Hom S)
    (hq : ∀ {p q : ℕ} (a : S.obj p) (g : Ord q p), (Fibre.sub π a g).pull.QuasiIso)
    (w : E.P.Hom T.forms)
    (c : ∀ i x, w.map i (E.ι.map i x) = π.pull.map i (f.map i x))

include c in
lemma local_comm (a : S.obj p) (i : ℕ) (x : M.obj i) :
    ((Fibre.snd π a).pull.comp w).map i (E.ι.map i x) =
      (Fibre.fst π a).pull.map i ((atCell f a).map i x) := by
  change (Fibre.snd π a).pull.map i (w.map i _) = _
  rw [c]
  exact congrArg (fun u => u.pull.map i (f.map i x)) (Fibre.square π a)

def localEval (c : ∀ i x, w.map i (E.ι.map i x) = π.pull.map i (f.map i x))
    (a : S.obj p) : ((E.localModule I f).obj a).Map ((liftSystem π).obj a) :=
  E.evaluate I (atCell f a) (Fibre.fst π a).pull ((Fibre.snd π a).pull.comp w)
    (E.local_comm f π w c a)

theorem comparison (hr : M.Reduced) :
    Comparison (E.globalModule I f hr) (globalLift π hq) (E.evaluate I f π.pull w c)
      (fun a => E.localEval I f π w c a) where
  square g e i x := E.ev_natural I (Fibre.fst π _).pull ((Fibre.snd π _).pull.comp w)
    (Fibre.fst π _).pull ((Fibre.snd π _).pull.comp w) (restrict g).pull
    (Fibre.along π g e).pull (fun _ _ => rfl) (fun _ _ => rfl) i x
  equiv a i x := E.ev_natural I π.pull w (Fibre.fst π a).pull ((Fibre.snd π a).pull.comp w)
    (S.cell a).pull (Fibre.snd π a).pull
    (fun j y => congrArg (fun u => u.pull.map j y) (Fibre.square π a))
    (fun _ _ => rfl) i x

include hq in
theorem local_quasi (hr : M.Reduced) (hf : f.QuasiIso) (v : S.obj 0) (hs : S.Based v)
    (ht : T.forms.SimplyConnected) (acy : ∀ i, Subsingleton (T.forms.H (i+1)))
    (a : S.obj p) : (E.localEval I f π w c a).Quasi :=
  (E.comparison I f π hq w c hr).quasi hs (E.evaluate_quasi I f π.pull w c hr hf ht acy) a

end Extension

theorem fibre_comparison : FibreComparison := by
  intro S T π v hs hq ht acy M E hr fin f hf zero
  let I : Frame E.F := ⟨fun i => Module.finrank ℚ (E.F.obj i),
    fun i => by have := fin i; exact Module.finBasis ℚ _⟩
  obtain ⟨w,c⟩ := E.extends_to _ acy (π.pull.comp f)
  exact E.on_fibre I (Extension.atCell f v) (Fibre.fst π v).pull
    ((Fibre.snd π v).pull.comp w) (E.local_comm f π w c v)
    hr zero (standard_connected 0).unit_ne (standard_seed 0)
    (E.local_quasi I f π hq w c hr hf v hs ht acy v)

end Monodromy.PL.Bar
