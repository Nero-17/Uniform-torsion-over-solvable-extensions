import AtlasSection22Det
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem sectionDet22_columns {F : Type} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (d : Fin m → F) (hd : ∀ l, d l ≠ 0) (t z : F) :
    t = (Matrix.of fun k l => A k l / (d l)^2).det * z ↔
    t * (∏ l, (d l)^2) = A.det * z := by
  have hmul : (Matrix.of fun k l => A k l / (d l)^2) *
      Matrix.diagonal (fun l => (d l)^2) = A := by
    ext k l
    rw [Matrix.mul_diagonal, Matrix.of_apply, div_mul_cancel₀ _ (pow_ne_zero _ (hd l))]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hne : (∏ l, (d l)^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hd l)
  rw [← hdet, mul_right_comm _ (∏ l, (d l)^2) z, mul_left_inj' hne]

#print axioms sectionDet22_columns
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
