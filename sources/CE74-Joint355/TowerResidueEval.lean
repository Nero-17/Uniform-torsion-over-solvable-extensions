import TowerResidueDiv

namespace Q473Plus.Cad.LocalCoefficients
set_option maxHeartbeats 1600000

variable {k K P : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P] (D : LocalCoefficients k K P)

noncomputable def ratioCoord (i : Fin D.r) (j : Fin D.s) (l : Fin D.r) :
    Algebra.adjoin k (insert (D.v i j)⁻¹ (Set.range fun t => D.x t / D.x i)) :=
  ⟨D.x l / D.x i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨l, rfl⟩)⟩

noncomputable def ratioEval (i : Fin D.r) (j : Fin D.s) :=
  MvPolynomial.aeval (R := k) (D.ratioCoord i j)

theorem ratio_residue_embedding
    (F : P →ₗ[k] MvPolynomial (Fin D.r) k)
    (coeff : ∀ i j, D.x i ≠ 0 → D.v i j ≠ 0 → ∀ z,
      ∃ c, D.a i j z = D.ratioEval i j (F z) * c)
    (inactive : ∀ i j, D.x i = 0 ∨ D.v i j = 0 → D.a i j = 0) :
    ∃ f : LinearMap.range D.residues →ₗ[k]
      (MvPolynomial (Fin D.r) k ⧸ Ideal.span {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)}),
      Function.Injective f := by
  apply D.residue_embedding (D.hyperplaneClass F)
  intro z hz i j
  by_cases bad : D.x i = 0 ∨ D.v i j = 0
  · rw [inactive i j bad, LinearMap.zero_apply]
    exact dvd_zero _
  obtain ⟨hi, hj⟩ := not_or.mp bad
  have he : D.ratioEval i j (MvPolynomial.X D.o) = D.h i j := by
    rw [ratioEval, MvPolynomial.aeval_X]
    exact Subtype.ext (D.heq i j hi hj).symm
  have hm : F z ∈ Ideal.span {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)} :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hz
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨c, hc⟩ := coeff i j hi hj z
  exact ⟨D.ratioEval i j q * c, by rw [hc, hq, map_mul, he, mul_assoc]⟩

end Q473Plus.Cad.LocalCoefficients
