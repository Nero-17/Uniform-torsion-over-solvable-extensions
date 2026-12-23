import s04_1080split_3_conditional

namespace Q473.Cotangent1080

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {I : Type*} [Fintype I] (d : I → ℕ)
  (D : ∀ i, V →ₗ[K] (Fin (d i) → K))
  (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
  (u : ∀ i, Fin (d i) → V)

theorem volume_change_frame :
    volume d (fun i => (M i).mulVecLin.comp (D i)) u =
      (∏ i, (M i).det) * volume d D u := by
  unfold volume
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Matrix.det_mul]
  congr 1

theorem volume_change_frame_coeff (hM : ∀ i, (M i).det ≠ 0) (c : K) :
    (c * (∏ i, (M i).det)⁻¹) *
      volume d (fun i => (M i).mulVecLin.comp (D i)) u = c * volume d D u := by
  have hn : (∏ i, (M i).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hM i
  rw [volume_change_frame, mul_assoc, ← mul_assoc (∏ i, (M i).det)⁻¹,
    inv_mul_cancel₀ hn, one_mul]

end Q473.Cotangent1080

#print axioms Q473.Cotangent1080.volume_change_frame
#print axioms Q473.Cotangent1080.volume_change_frame_coeff
