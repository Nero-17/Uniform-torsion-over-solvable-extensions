import TowerTrimSubspace
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
structure RestrictionRealization {K P : Type} [Field K] [Algebra ℂ K]
    [AddCommGroup P] [Module ℂ P] (T : LocalCoefficients ℂ K P)
    (U : Type) [AddCommGroup U] [Module ℂ U] where
  F : P →ₗ[ℂ] MvPolynomial (Fin T.r) ℂ
  homogeneous : Submodule ℂ (MvPolynomial (Fin T.r) ℂ ⧸
    Ideal.span {(MvPolynomial.X T.o : MvPolynomial (Fin T.r) ℂ)})
  identify : homogeneous ≃ₗ[ℂ] U
  bounded : ∀ z, T.hyperplaneClass F z ∈ homogeneous
  coeff : ∀ i j, T.x i ≠ 0 → T.v i j ≠ 0 → ∀ z,
    ∃ c, T.a i j z = T.ratioEval i j (F z) * c
theorem RestrictionRealization.embedding {K P : Type} [Field K] [Algebra ℂ K]
    [AddCommGroup P] [Module ℂ P] {T : LocalCoefficients ℂ K P}
    {U : Type} [AddCommGroup U] [Module ℂ U] (R : RestrictionRealization T U) :
    ∃ f : LinearMap.range T.trim.residues →ₗ[ℂ] U, Function.Injective f := by
  obtain ⟨f, hf⟩ := trimmed_residue_subspace T R.F R.homogeneous R.bounded R.coeff
  exact ⟨R.identify.toLinearMap.comp f, R.identify.injective.comp hf⟩
end Q473Plus.Cad
