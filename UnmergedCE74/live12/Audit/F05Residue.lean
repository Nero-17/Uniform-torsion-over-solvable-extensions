import B05ComponentRange
import CadResidue

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_component_residue_ranges05
    (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {C : Type*} [Finite C] (K : C → Type) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
    (τ : ∀ c, (AlgebraicClosure (K c) ≃ₐ[K c] AlgebraicClosure (K c)) →* Ambient)
    (cont : ∀ c, Continuous (τ c))
    (point : ∀ i, ∃ (c : C) (E : IntermediateField (K c) (AlgebraicClosure (K c)))
        (_ : FiniteDimensional (K c) E), Module.finrank (K c) E ≤ d ∧
        ∃ a : Ambient,
          (↑((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range : Set Ambient) =
          Set.range (fun σ : AlgebraicClosure (K c) ≃ₐ[↥E] AlgebraicClosure (K c) =>
            τ c (σ.restrictScalars (K c)))) :
    IntegralTypes g d p := by
  apply integralTypes_of_component_ranges analytic dual K τ cont
  intro i
  obtain ⟨c,E,fd,deg,a,eq⟩ := point i
  letI := fd
  refine ⟨c,E,fd,deg,a,?_⟩
  have h := CadResidue.residue_aut_range E (τ c).range (τ c).rangeRestrict
  have he : (τ c).range.subtype.comp (τ c).rangeRestrict = τ c := by ext x; rfl
  rw [he] at h
  exact SetLike.coe_injective (eq.trans h)
end Q473Plus
