import s08_2138_matrix

namespace Q473.CE74.Matrix2138
open LieAlgebra.SpecialLinear

variable (O : Type*) [CommRing O] {M : Type*} [LieRing M] [LieAlgebra O M]

private theorem last_diag (X : sl (Fin 2) O) : X.val 1 1 = -X.val 0 0 := by
  have ht : Matrix.trace X.val = 0 := X.property
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact ht

set_option maxHeartbeats 800000 in
theorem triple_hom (e f h : M)
    (he : ⁅h, e⁆ = (2 : O) • e) (hf : ⁅f, h⁆ = (2 : O) • f)
    (hh : ⁅e, f⁆ = h) :
    ∃ u : sl (Fin 2) O →ₗ⁅O⁆ M, u (E O) = e ∧ u (F O) = f ∧ u (H O) = h := by
  let t : sl (Fin 2) O →ₗ[O] M :=
    { toFun := fun X => X.val 0 1 • e + X.val 1 0 • f + X.val 0 0 • h
      map_add' := by
        intro X Y
        change (X.val 0 1 + Y.val 0 1) • e + (X.val 1 0 + Y.val 1 0) • f +
          (X.val 0 0 + Y.val 0 0) • h = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro a X
        change (a * X.val 0 1) • e + (a * X.val 1 0) • f +
          (a * X.val 0 0) • h = a • (X.val 0 1 • e + X.val 1 0 • f + X.val 0 0 • h)
        simp only [smul_add, mul_smul] }
  have eh : ⁅e, h⁆ = -((2 : O) • e) := by rw [← he, lie_skew]
  have fh : ⁅h, f⁆ = -((2 : O) • f) := by rw [← hf, lie_skew]
  have fe : ⁅f, e⁆ = -h := by rw [← hh, lie_skew]
  have bracket (X Y : sl (Fin 2) O) : t ⁅X,Y⁆ = ⁅t X,t Y⁆ := by
    change (⁅X,Y⁆ : sl (Fin 2) O).val 0 1 • e +
      (⁅X,Y⁆ : sl (Fin 2) O).val 1 0 • f + (⁅X,Y⁆ : sl (Fin 2) O).val 0 0 • h =
      ⁅X.val 0 1 • e + X.val 1 0 • f + X.val 0 0 • h,
       Y.val 0 1 • e + Y.val 1 0 • f + Y.val 0 0 • h⁆
    rw [sl_bracket]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      last_diag O X, last_diag O Y, add_lie, lie_add, smul_lie, lie_smul,
      lie_self, he, hf, hh, eh, fh, fe, smul_zero]
    module
  let u : sl (Fin 2) O →ₗ⁅O⁆ M := { toLinearMap := t, map_lie' := fun {X Y} => bracket X Y }
  refine ⟨u, ?_, ?_, ?_⟩
  · change (E O).val 0 1 • e + (E O).val 1 0 • f + (E O).val 0 0 • h = e
    simp [E, Matrix.single_apply]
  · change (F O).val 0 1 • e + (F O).val 1 0 • f + (F O).val 0 0 • h = f
    simp [F, Matrix.single_apply]
  · change (H O).val 0 1 • e + (H O).val 1 0 • f + (H O).val 0 0 • h = h
    simp [H, Matrix.single_apply]

#print axioms triple_hom
end Q473.CE74.Matrix2138
