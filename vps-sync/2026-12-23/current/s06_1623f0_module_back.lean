import s06_1623f0_conditional

namespace Q473.Signed1623

variable {n : Type} [Fintype n] [DecidableEq n]
  {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]

/-- The same successful coordinate matrix supplies both the scalar and the
reverse intertwiner on the original integral modules. -/
theorem module_back (A : Rᵐᵒᵖ →+* Module.End ℤ M)
    (B : Rᵐᵒᵖ →+* Module.End ℤ N)
    (b : Module.Basis n ℤ M) (c : Module.Basis n ℤ N)
    (x : M →ₗ[ℤ] N) (hx : ∀ r, x.comp (A r) = (B r).comp x)
    (T : Mat n) (ht : T = LinearMap.toMatrix b c x)
    (D : ℤ) (hd : T.det ≠ 0) (hb : |T.det| ≤ D) :
    ∃ (y : N →ₗ[ℤ] M) (a : ℤ), LinearMap.toMatrix c b y = back T ∧
      a = |T.det| ∧ 0 < a ∧ a ≤ D ∧
      (∀ r, y.comp (B r) = (A r).comp y) ∧
      y.comp x = a • (LinearMap.id : M →ₗ[ℤ] M) ∧
      x.comp y = a • (LinearMap.id : N →ₗ[ℤ] N) := by
  let y := (LinearMap.toMatrix c b).symm (back T)
  have hy : LinearMap.toMatrix c b y = back T :=
    (LinearMap.toMatrix c b).apply_symm_apply _
  refine ⟨y, |T.det|, hy, rfl, abs_pos.mpr hd, hb, ?_, ?_, ?_⟩
  · intro r
    have fwd : T * LinearMap.toMatrix b b (A r) =
        LinearMap.toMatrix c c (B r) * T := by
      rw [ht, ← LinearMap.toMatrix_comp b b c, ← LinearMap.toMatrix_comp b c c, hx r]
    apply (LinearMap.toMatrix c b).injective
    rw [LinearMap.toMatrix_comp c c b, LinearMap.toMatrix_comp c b b, hy]
    exact reverse_action hd fwd
  · apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b c b, hy, ← ht, map_smul, LinearMap.toMatrix_id]
    exact (composites T).1
  · apply (LinearMap.toMatrix c c).injective
    rw [LinearMap.toMatrix_comp c b c, hy, ← ht, map_smul, LinearMap.toMatrix_id]
    exact (composites T).2

end Q473.Signed1623
