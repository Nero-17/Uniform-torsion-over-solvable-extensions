import TowerChartMultiplier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
theorem trimmed_residue_subspace {K P : Type} [Field K] [Algebra ℂ K]
    [AddCommGroup P] [Module ℂ P] (T : LocalCoefficients ℂ K P)
    (F : P →ₗ[ℂ] MvPolynomial (Fin T.r) ℂ)
    (U : Submodule ℂ (MvPolynomial (Fin T.r) ℂ ⧸
      Ideal.span {(MvPolynomial.X T.o : MvPolynomial (Fin T.r) ℂ)}))
    (bounded : ∀ z, T.hyperplaneClass F z ∈ U)
    (coeff : ∀ i j, T.x i ≠ 0 → T.v i j ≠ 0 → ∀ z,
      ∃ c, T.a i j z = T.ratioEval i j (F z) * c) :
    ∃ f : LinearMap.range T.trim.residues →ₗ[ℂ] U, Function.Injective f := by

  let restr := (T.hyperplaneClass (F)).codRestrict (U) (bounded)
  apply T.trim.residue_embedding restr
  intro z hz i j
  by_cases bad : T.x i = 0 ∨ T.v i j = 0
  · rw [T.trim_inactive i j bad, LinearMap.zero_apply]
    exact dvd_zero _
  obtain ⟨hi, hj⟩ := not_or.mp bad
  rw [T.trim_active i j hi hj]
  have he : T.ratioEval i j (MvPolynomial.X T.o) = T.h i j := by
    unfold LocalCoefficients.ratioEval
    rw [MvPolynomial.aeval_X]
    exact Subtype.ext (T.heq i j hi hj).symm
  have hzero : T.hyperplaneClass (F) z = 0 := congrArg Subtype.val hz
  have hmz : F z ∈ Ideal.span {(MvPolynomial.X T.o : MvPolynomial (Fin T.r) ℂ)} :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hzero
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmz
  obtain ⟨c, hc⟩ := coeff i j hi hj z
  change T.h i j ∣ T.a i j z
  change T.a i j z = T.ratioEval i j (F z) * c at hc
  exact ⟨T.ratioEval i j w * c, by rw [hc, hw, map_mul, he, mul_assoc]⟩

end Q473Plus.Cad

