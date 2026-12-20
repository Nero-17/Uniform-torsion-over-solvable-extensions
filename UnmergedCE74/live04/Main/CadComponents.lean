import Q473Plus.ActualSpecializations

namespace Q473Plus

open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {p g d : ℕ} [Fact p.Prime]

local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

/-- The base and representation are fixed per component. The field of a
point is allowed to vary with the member of the original family. -/
theorem integralTypes_of_component_specializations
    (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {C : Type*} [Finite C] (K : C → Type) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
    (H : C → Subgroup Ambient)
    (ρ : ∀ c, (AlgebraicClosure (K c) ≃ₐ[K c] AlgebraicClosure (K c)) →* H c)
    (sur : ∀ c, Function.Surjective (ρ c)) (cont : ∀ c, Continuous (ρ c))
    (point : ∀ i, ∃ (c : C) (E : IntermediateField (K c) (AlgebraicClosure (K c)))
        (_ : FiniteDimensional (K c) E), Module.finrank (K c) E ≤ d ∧
        ∃ a : Ambient,
          ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
          E.fixingSubgroup.map ((H c).subtype.comp (ρ c))) :
    IntegralTypes g d p := by
  apply integralTypes_of_specializations analytic dual (Set.range H) (Set.finite_range H)
  intro i
  obtain ⟨c, E, fd, deg, a, eq⟩ := point i
  exact ⟨H c, ⟨c, rfl⟩, K c, inferInstance, inferInstance, E, fd, deg,
    ρ c, sur c, cont c, a, eq⟩

end Q473Plus
