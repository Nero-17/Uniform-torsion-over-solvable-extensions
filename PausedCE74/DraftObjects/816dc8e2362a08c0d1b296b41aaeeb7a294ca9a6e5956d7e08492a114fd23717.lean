import Legendre473RefinedPullback

noncomputable section
namespace Q473.Legendre473
variable {L : Type} [Field L] [Algebra ℚ L]

private theorem projectedAway (f : sumPairRing →ₐ[ℚ] L) (d : sumPairRing)
    (h : refinedChartPairOn (f.comp sumPairLeft) (f.comp sumPairRight)
      (algebraMap sumPairRing (Localization.Away d))) :
    ∃! g : Localization.Away d →ₐ[ℚ] L,
      ∀ a, g (algebraMap sumPairRing (Localization.Away d) a) = f a := by
  obtain ⟨g, hl, hr⟩ := h
  have he : g.comp (IsScalarTower.toAlgHom ℚ sumPairRing (Localization.Away d)) = f := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext hl
    · exact AlgHom.ext hr
  refine ⟨g, fun a => DFunLike.congr_fun he a, ?_⟩
  intro k hk
  have e : k.toRingHom = g.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro a
    exact (hk a).trans (DFunLike.congr_fun he a).symm
  exact AlgHom.ext fun a => DFunLike.congr_fun e a

theorem projectedBranch (f : sumPairRing →ₐ[ℚ] L) :
    (∃ d : sumPairRing, (d = inversePairDX ∨ d = sumPairDen) ∧
      ∃! g : Localization.Away d →ₐ[ℚ] L,
        ∀ a, g (algebraMap sumPairRing (Localization.Away d) a) = f a) ∨
    (∃ d z : sumPairRing, ((d = inversePairDelta ∧ z = inversePairDX) ∨
      (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! g : refinedSecondRing d z →ₐ[ℚ] L,
        ∀ a, g (refinedSecondMap d z (refinedFirstMap d a)) = f a) := by
  by_cases hd : refinedChartPairOn (f.comp sumPairLeft) (f.comp sumPairRight)
      (algebraMap sumPairRing (Localization.Away inversePairDX))
  · exact Or.inl ⟨inversePairDX, Or.inl rfl, projectedAway f _ hd⟩
  by_cases hs : refinedChartPairOn (f.comp sumPairLeft) (f.comp sumPairRight)
      (algebraMap sumPairRing (Localization.Away sumPairDen))
  · exact Or.inl ⟨sumPairDen, Or.inr rfl, projectedAway f _ hs⟩
  obtain ⟨d, z, hdz, g, ⟨hl, hr⟩, _⟩ :=
    refinedInverseBranchesUnique (f.comp sumPairLeft) (f.comp sumPairRight) hd hs
  have he : (g.comp (refinedSecondMap d z)).comp (refinedFirstMap d) = f := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext hl
    · exact AlgHom.ext hr
  refine Or.inr ⟨d, z, hdz, g, fun a => DFunLike.congr_fun he a, ?_⟩
  intro k hk
  exact refinedPullbackUnique d z k g fun a => (hk a).trans (DFunLike.congr_fun he a).symm

end Q473.Legendre473
