import Q473Plus.ActualSpecializations

namespace Q473Plus.CadResidue

open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

/-- The subgroup fixing E acts through the same representation as the ambient group. -/
theorem restriction_range {G M : Type*} [Group G] [Group M]
    (D : Subgroup G) (H : Subgroup M) (ρ : G →* H) :
    (H.subtype.comp (ρ.comp D.subtype)).range = D.map (H.subtype.comp ρ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Use the same algebraic closure for the finite extension and for its base. -/
theorem residue_aut_range {K : Type} [Field K]
    (E : IntermediateField K (AlgebraicClosure K))
    {M : Type*} [Group M] (H : Subgroup M)
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H) :
    (Set.range fun σ : AlgebraicClosure K ≃ₐ[↥E] AlgebraicClosure K =>
      H.subtype (ρ (σ.restrictScalars K))) =
    (↑(E.fixingSubgroup.map (H.subtype.comp ρ)) : Set M) := by
  ext y
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.restrictScalars K, ?_, rfl⟩
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    exact σ.commutes (⟨x, hx⟩ : E)
  · rintro ⟨σ, hσ, rfl⟩
    let τ : AlgebraicClosure K ≃ₐ[↥E] AlgebraicClosure K :=
      { σ.toRingEquiv with
        commutes' := fun x => (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ x.val x.property }
    refine ⟨τ, ?_⟩
    have he : τ.restrictScalars K = σ := by ext x; rfl
    exact congrArg (fun γ => H.subtype (ρ γ)) he

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_restricted_actions (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (S : Set (Subgroup Ambient)) (fin : S.Finite)
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ ∧ Continuous ρ ∧ ∃ a : Ambient,
          (↑((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range : Set Ambient) =
          (Set.range fun σ : AlgebraicClosure K ≃ₐ[↥E] AlgebraicClosure K =>
            H.subtype (ρ (σ.restrictScalars K)))) :
    IntegralTypes g d p := by
  apply integralTypes_of_specializations analytic dual S fin
  intro i
  obtain ⟨H,hH,K,field,nf,E,fd,deg,ρ,sur,cont,a,eq⟩ := fibres i
  refine ⟨H,hH,K,field,nf,E,fd,deg,ρ,sur,cont,a,?_⟩
  exact SetLike.coe_injective (eq.trans (residue_aut_range E H ρ))

end Q473Plus.CadResidue

