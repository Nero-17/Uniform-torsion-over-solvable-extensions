import TowerResidueEval

namespace Q473Plus.Cad.LocalCoefficients
set_option maxHeartbeats 1800000

variable {k K P : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P] (D : LocalCoefficients k K P)

open Classical in
noncomputable def trim : LocalCoefficients k K P :=
  { D with
    a := fun i j => if D.x i = 0 ∨ D.v i j = 0 then 0 else D.a i j
    form := by
      intro b hb i j hi hj
      obtain ⟨t, ht, h⟩ := D.form b hb i j hi hj
      refine ⟨t, ht, ?_⟩
      rw [if_neg (not_or.mpr ⟨hi, hj⟩)]
      exact h }

theorem trim_active (i : Fin D.r) (j : Fin D.s) (hi : D.x i ≠ 0) (hj : D.v i j ≠ 0) :
    D.trim.a i j = D.a i j := by
  exact if_neg (not_or.mpr ⟨hi, hj⟩)

theorem trim_inactive (i : Fin D.r) (j : Fin D.s) (bad : D.x i = 0 ∨ D.v i j = 0) :
    D.trim.a i j = 0 := by
  exact if_pos bad

theorem trim_residue_embedding
    (F : P →ₗ[k] MvPolynomial (Fin D.r) k)
    (coeff : ∀ i j, D.x i ≠ 0 → D.v i j ≠ 0 → ∀ z,
      ∃ c, D.a i j z = D.ratioEval i j (F z) * c) :
    ∃ f : LinearMap.range D.trim.residues →ₗ[k]
      (MvPolynomial (Fin D.r) k ⧸ Ideal.span {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) k)}),
      Function.Injective f := by
  apply D.trim.ratio_residue_embedding F _ D.trim_inactive
  intro i j hi hj z
  obtain ⟨c, hc⟩ := coeff i j hi hj z
  refine ⟨c, ?_⟩
  rw [D.trim_active i j hi hj]
  exact hc

end Q473Plus.Cad.LocalCoefficients
