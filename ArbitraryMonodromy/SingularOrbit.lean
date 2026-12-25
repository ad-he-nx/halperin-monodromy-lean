module

public import ArbitraryMonodromy.SingularLine

@[expose] public section

/-! The projective unitary action on rank-one orthogonal projections.
Its stabilizer at the first coordinate projection is the image of
the unitary block inclusion. -/

noncomputable section
namespace Monodromy.Projective.PU
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def conjugate (ι : Type) [Fintype ι] [DecidableEq ι] :
    U ι →* Function.End (Matrix ι ι ℂ) where
  toFun u M := u.val * M * star u.val
  map_one' := by
    funext M
    change 1 * M * star (1 : Matrix ι ι ℂ) = M
    rw [star_one,one_mul,mul_one]
  map_mul' u v := by
    funext M
    change u.val * v.val * M * star (u.val * v.val) =
      u.val * (v.val * M * star v.val) * star u.val
    simp only [star_mul,mul_assoc]

def act (ι : Type) [Fintype ι] [DecidableEq ι] :
    GroupQuot ι →* Function.End (Matrix ι ι ℂ) :=
  QuotientGroup.lift _ (conjugate ι) (by
    rintro _ ⟨z,rfl⟩
    apply MonoidHom.mem_ker.mpr
    funext M
    change (z.val • 1) * M * star (z.val • (1 : Matrix ι ι ℂ)) = M
    rw [star_smul,star_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      smul_smul,(Unitary.mem_iff.mp z.property).1,one_smul])

lemma act_proj (u : U ι) (M : Matrix ι ι ℂ) :
    act ι (proj ι u) M = u.val * M * star u.val := rfl

lemma act_mul (g h : GroupQuot ι) (M : Matrix ι ι ℂ) :
    act ι (g*h) M = act ι g (act ι h M) := by
  rw [map_mul]
  rfl

lemma act_one (M : Matrix ι ι ℂ) : act ι 1 M = M := by rw [map_one]; rfl

lemma act_continuous (M : Matrix ι ι ℂ) : Continuous (fun g => act ι g M) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (fun u : U ι => u.val * M * star u.val)
  fun_prop

def point (ι : Type) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  fromBlocks 1 0 0 0

def orbit (g : GroupQuot (Unit ⊕ ι)) := act _ g (point ι)

lemma orbit_block (u : U ι) : orbit (block ι u) = point ι := by
  change fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 u.val * point ι *
    star (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 u.val) = _
  rw [point,star_eq_conjTranspose,fromBlocks_conjTranspose]
  simp [fromBlocks_multiply]

lemma orbit_proj (u : U (Unit ⊕ ι)) :
    orbit (proj _ u) = point ι ↔ fixesLine u := by
  constructor
  · intro h
    have e : u.val * point ι = point ι * u.val := by
      have e := congrArg (· * u.val) h
      rw [orbit,act_proj,Matrix.mul_assoc, (Unitary.mem_iff.mp u.property).1,Matrix.mul_one] at e
      exact e
    rw [← fromBlocks_toBlocks u.val,point,fromBlocks_multiply,fromBlocks_multiply] at e
    simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,
      add_zero] at e
    exact congrArg Matrix.toBlocks₂₁ e
  · intro hu
    obtain ⟨z,d,rfl⟩ := decomposition u hu
    rw [split_proj,orbit_block]

theorem orbit_eq_point (g : GroupQuot (Unit ⊕ ι)) : orbit g = point ι ↔ g ∈ stabilizer ι := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  exact (orbit_proj u).trans (mem_stabilizer u).symm

lemma orbit_eq_iff (g h : GroupQuot (Unit ⊕ ι)) :
    orbit g = orbit h ↔ g⁻¹ * h ∈ stabilizer ι := by
  rw [← orbit_eq_point]
  unfold orbit
  rw [act_mul]
  constructor
  · intro h
    rw [← h,← act_mul,inv_mul_cancel,act_one]
  · intro e
    have a := congrArg (act _ g) e
    rw [← act_mul,mul_inv_cancel,act_one] at a
    exact a.symm

abbrev Homogeneous (ι : Type) [Fintype ι] [DecidableEq ι] :=
  GroupQuot (Unit ⊕ ι) ⧸ stabilizer ι

def project (ι : Type) [Fintype ι] [DecidableEq ι] :
    Homogeneous ι → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  Quotient.lift orbit (fun a b e => (orbit_eq_iff a b).mpr (QuotientGroup.eq.mp (Quotient.sound e)))

lemma project_continuous (ι : Type) [Fintype ι] [DecidableEq ι] : Continuous (project ι) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (act_continuous _)

lemma project_injective (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (project ι) := by
  intro g h
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective h
  exact fun e => QuotientGroup.eq.mpr ((orbit_eq_iff g h).mp e)

end Monodromy.Projective.PU
