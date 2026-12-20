import ExactJoinLie19Split

namespace Q473Plus.Lie.Greenberg
open KaehlerDifferential
open scoped TensorProduct

theorem cotangent_polynomial_expansion
    {σ : Type} [Fintype σ]
    (B K : Type) [CommRing B] [Field K]
    [Algebra ℚ B] [Algebra (MvPolynomial σ ℚ) B]
    [IsScalarTower ℚ (MvPolynomial σ ℚ) B] [Algebra B K]
    (l : TensorProduct B K (KaehlerDifferential ℚ B) →ₗ[B]
      (RingHom.ker (algebraMap B K)).Cotangent)
    (hl : l.comp (kerCotangentToTensor ℚ B K) = LinearMap.id)
    (f : MvPolynomial σ ℚ)
    (hf : algebraMap (MvPolynomial σ ℚ) B f ∈ RingHom.ker (algebraMap B K)) :
    (RingHom.ker (algebraMap B K)).toCotangent
        ⟨algebraMap (MvPolynomial σ ℚ) B f, hf⟩ =
      ∑ i : σ, algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.pderiv i f) •
        l ((1 : K) ⊗ₜ[B] D ℚ B
          (algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.X i))) := by
  let x : RingHom.ker (algebraMap B K) :=
    ⟨algebraMap (MvPolynomial σ ℚ) B f, hf⟩
  have hx := LinearMap.congr_fun hl
    ((RingHom.ker (algebraMap B K)).toCotangent x)
  rw [LinearMap.comp_apply, LinearMap.id_apply,
    kerCotangentToTensor_toCotangent] at hx
  have hd := congrArg
    (KaehlerDifferential.map ℚ ℚ (MvPolynomial σ ℚ) B)
    (polynomial_differential_coordinates f)
  simp only [map_sum, map_smul, KaehlerDifferential.map_D] at hd
  have hd' :
      ∑ i : σ, algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.pderiv i f) •
        D ℚ B (algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.X i)) =
      D ℚ B (algebraMap (MvPolynomial σ ℚ) B f) := by
    simpa only [IsScalarTower.algebraMap_smul] using hd
  let t := TensorProduct.mk B K (KaehlerDifferential ℚ B) (1 : K)
  refine hx.symm.trans ?_
  change (l.comp t) (D ℚ B (algebraMap (MvPolynomial σ ℚ) B f)) = _
  rw [← hd', map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end Q473Plus.Lie.Greenberg
