import Q473.ModelBridge.Coordinates
namespace Q473Plus.Effect.RankTables
open Q473.ModelBridge Module
theorem betti_change {S T U : Type} [Ring S] [AddCommGroup T] [AddCommGroup U]
    [Module ℝ U] {n : ℕ} (r : S →+* Module.End ℤ T) (b : T ≃ₗ[ℤ] (Fin n → ℤ))
    (a : S → Module.End ℝ U) (u w : Module.Basis (Fin n) ℝ U) (inc : T →+ U)
    (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = u i)
    (compat : ∀ s t, inc (r s t) = a s (inc t)) :
    ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, ∀ s,
      P.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r b s) =
      LinearMap.toMatrix w w (a s) * P.val := by
  have hex (t : T) : inc t = ∑ i, (b t i : ℝ) • u i := by
    have h : b t = ∑ i, (b t i) • (Pi.single i 1 : Fin n → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have ht := congrArg b.symm h
    rw [LinearEquiv.symm_apply_apply, map_sum] at ht
    have hi := congrArg inc ht
    simp only [map_sum, map_zsmul, matchBasis] at hi
    simpa only [Int.cast_smul_eq_zsmul] using hi
  refine ⟨⟨w.toMatrix u, u.toMatrix w, w.toMatrix_mul_toMatrix_flip u,
    u.toMatrix_mul_toMatrix_flip w⟩, fun s => ?_⟩
  have hm : (Int.castRingHom ℝ).mapMatrix (matrixAction r b s) =
      LinearMap.toMatrix u u (a s) := by
    ext i j
    have h := matrixAction_mulVec r b s (b.symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply] at h
    have hv := hex (r s (b.symm (Pi.single j 1)))
    rw [compat, matchBasis, ← h] at hv
    rw [LinearMap.toMatrix_apply, hv]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finsupp.single_apply]
  rw [hm]
  change w.toMatrix u * _ = _ * w.toMatrix u
  rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
end Q473Plus.Effect.RankTables
