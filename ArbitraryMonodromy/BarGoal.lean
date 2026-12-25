module

public import ArbitraryMonodromy.BarAtPoint
public import ArbitraryMonodromy.BarConnected
public import ArbitraryMonodromy.FilteredDeckSystem

@[expose] public section

/-! The fibre comparison, parameterized by a free acyclic extension. -/
namespace Monodromy.PL.Bar
open Shape

def FibreComparison : Prop :=
  ∀ {S T : Shape} (π : T.Hom S) (v : S.obj 0), S.Based v →
    (∀ {p q : ℕ} (a : S.obj p) (f : Ord q p), (Fibre.sub π a f).pull.QuasiIso) →
    T.forms.SimplyConnected → (∀ i, Subsingleton (T.forms.H (i+1))) →
    ∀ {M : DGA ℚ} (E : Extension M), M.Reduced →
      (∀ i, FiniteDimensional ℚ (E.F.obj i)) →
      ∀ f : M.Hom S.forms, f.QuasiIso →
        (∀ i, 0 < i → ∀ x, (S.cell v).pull.map i (f.map i x) = 0) →
          ∃ r : E.F.Hom (Fibre π v).forms, r.QuasiIso

end Monodromy.PL.Bar
