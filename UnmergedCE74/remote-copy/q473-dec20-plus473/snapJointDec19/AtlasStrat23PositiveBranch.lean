import AtlasStrat23Positive

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ChildTags

theorem positiveBranchSpecialize {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] (d : Ranked K) {m : ℕ}
    (sm : SmoothOfRelativeDimension m d.family.π) (hm : m ≠ 0)
    (valid : ∃ b, d.family.valid b)
    (build : ∀ b, d.family.valid b → 0 < m →
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
        (u : Spec (CommRingCat.of Ω) ⟶ d.family.B),
        SmoothOfRelativeDimension m (pullback.snd d.family.π u)) →
      CertifiedPowerInput d) : CertifiedPowerInput d := by
  obtain ⟨b,hb⟩ := valid
  apply build b hb (Nat.pos_of_ne_zero hm)
  intro Ω inst ac u
  exact MorphismProperty.of_isPullback
    (self := smoothOfRelativeDimension_isStableUnderBaseChange m)
    (IsPullback.of_hasPullback d.family.π u) sm

#print axioms positiveBranchSpecialize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
