module

public import ArbitraryMonodromy.FilteredSphere

@[expose] public section

/-! The wedge of two based spheres, realized inside their product. -/

noncomputable section
namespace Monodromy.Singular.Sphere
variable {E : Type} [NormedAddCommGroup E]

abbrev W (b : Shell E) := {z : Shell E × Shell E // z.1 = b ∨ z.2 = b}

def in₀ (b : Shell E) : C(Shell E,W b) :=
  ⟨fun x => ⟨(x,b),Or.inr rfl⟩,by fun_prop⟩

def in₁ (b : Shell E) : C(Shell E,W b) :=
  ⟨fun x => ⟨(b,x),Or.inl rfl⟩,by fun_prop⟩

end Monodromy.Singular.Sphere
