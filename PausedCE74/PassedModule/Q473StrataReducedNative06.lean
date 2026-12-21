import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry MvPolynomial Payload Strat22
theorem chartGenericReducedNative06 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (S : Submonoid (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)) :
    AlgebraicGeometry.IsReduced (chartFamily E g).X ∧
    _root_.IsReduced (Localization S) := by
  letI : IsIntegral (chartFamily E g).X := by
    change IsIntegral (Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)))
    exact (affine_isIntegral_iff _).mpr (by infer_instance)
  exact ⟨inferInstance, inferInstance⟩
end Q473Plus.Effect.FiniteProof.Strat23Support

