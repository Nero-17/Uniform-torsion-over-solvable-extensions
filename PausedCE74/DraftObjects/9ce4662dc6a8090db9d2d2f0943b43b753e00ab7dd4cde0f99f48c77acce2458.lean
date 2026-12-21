import CadComponents

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_component_ranges
    (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {C : Type*} [Finite C] (K : C → Type) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
    (τ : ∀ c, (AlgebraicClosure (K c) ≃ₐ[K c] AlgebraicClosure (K c)) →* Ambient)
    (cont : ∀ c, Continuous (τ c))
    (point : ∀ i, ∃ (c : C) (E : IntermediateField (K c) (AlgebraicClosure (K c)))
        (_ : FiniteDimensional (K c) E), Module.finrank (K c) E ≤ d ∧
        ∃ a : Ambient,
          ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
          E.fixingSubgroup.map (τ c)) :
    IntegralTypes g d p := by
  refine integralTypes_of_component_specializations analytic dual K
    (fun c => (τ c).range) (fun c => (τ c).rangeRestrict) ?_ ?_ ?_
  · intro c y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  · intro c
    exact (cont c).subtype_mk (fun x => show τ c x ∈ (τ c).range from ⟨x,rfl⟩)
  · intro i
    obtain ⟨c,E,fd,deg,a,eq⟩ := point i
    have h : (τ c).range.subtype.comp (τ c).rangeRestrict = τ c := by
      ext x
      rfl
    exact ⟨c,E,fd,deg,a,by rw [h]; exact eq⟩

end Q473Plus
