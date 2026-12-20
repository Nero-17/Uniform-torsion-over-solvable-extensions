import ExactJoinLie19Expand

namespace Q473Plus.Lie.Greenberg
open IsLocalRing KaehlerDifferential
open scoped TensorProduct

theorem cotangent_vectors {σ : Type} [Fintype σ]
    (B : Type) [CommRing B] [IsLocalRing B]
    [Algebra ℚ B] [Algebra (MvPolynomial σ ℚ) B]
    [IsScalarTower ℚ (MvPolynomial σ ℚ) B]
    [Algebra.FormallySmooth ℚ B]
    [Algebra.EssFiniteType ℚ (ResidueField B)] :
    ∃ w : σ → (maximalIdeal B).Cotangent,
      ∀ (f : MvPolynomial σ ℚ) (hf : algebraMap (MvPolynomial σ ℚ) B f ∈ maximalIdeal B),
      (maximalIdeal B).toCotangent ⟨algebraMap (MvPolynomial σ ℚ) B f,hf⟩ =
        ∑ i : σ, algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.pderiv i f) • w i := by
  obtain ⟨l,hl⟩ := generic_cotangent_split B (ResidueField B) residue_surjective
  have h : RingHom.ker (algebraMap B (ResidueField B)) = maximalIdeal B :=
    IsLocalRing.ker_residue
  rw [← h]
  refine ⟨fun i => l ((1 : ResidueField B) ⊗ₜ[B] D ℚ B
    (algebraMap (MvPolynomial σ ℚ) B (MvPolynomial.X i))),?_⟩
  intro f hf
  exact cotangent_polynomial_expansion B (ResidueField B) l hl f hf

end Q473Plus.Lie.Greenberg
