import TowerResidueEmbed

namespace Q473Plus.Cad.LocalCoefficients

variable {k K P : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P]

/-- The class of a polynomial representative modulo the hyperplane equation. -/
noncomputable def hyperplaneClass (D : LocalCoefficients k K P)
    (F : P →ₗ[k] MvPolynomial (Fin D.r) k) :=
  (Ideal.Quotient.mkₐ k (Ideal.span
    {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)})).toLinearMap.comp F

/-- A local trivialization may introduce a regular multiplier.  No
invertibility of this multiplier is needed for the restriction argument. -/
theorem polynomial_residue_embedding (D : LocalCoefficients k K P)
    (F : P →ₗ[k] MvPolynomial (Fin D.r) k)
    (eval : ∀ i j, MvPolynomial (Fin D.r) k →ₐ[k]
      Algebra.adjoin k (insert (D.v i j)⁻¹ (Set.range fun l => D.x l / D.x i)))
    (eqn : ∀ i j, eval i j (MvPolynomial.X D.o) = D.h i j)
    (coeff : ∀ i j z, ∃ c, D.a i j z = eval i j (F z) * c) :
    ∃ f : LinearMap.range D.residues →ₗ[k]
      (MvPolynomial (Fin D.r) k ⧸ Ideal.span {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)}),
      Function.Injective f := by
  apply D.residue_embedding (D.hyperplaneClass F)
  intro z hz i j
  have hm : F z ∈ Ideal.span {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)} :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hz
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨c, hc⟩ := coeff i j z
  exact ⟨eval i j q * c, by rw [hc, hq, map_mul, eqn, mul_assoc]⟩

end Q473Plus.Cad.LocalCoefficients
