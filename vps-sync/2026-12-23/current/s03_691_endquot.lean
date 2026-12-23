import Q473Plus.Surface.BracketSmall

namespace Q473Plus.Surface
open Matrix

theorem scaled_surface_endquot {R : Type*} [CommRing R] [IsDomain R]
    (D c a b p v w : R) (hp : p ≠ 0) (L r N : ℕ)
    (hN : 1 ≤ N) (hr : 4*L+2 ≤ r) :
    let S := scaledF D (p^L) c a b p (r*N)
    let P := surfaceP D (p^L) v w
    ∃! Φ : S →ₗ[R] Module.End R P, ∀ (M : S) (X : P),
      p^2 • (Φ M X).val = M.val *ᵥ X.val := by
  let S := scaledF D (p^L) c a b p (r*N)
  let P := surfaceP D (p^L) v w
  have hj : 4*L+2 ≤ r*N :=
    hr.trans (by simpa using Nat.mul_le_mul_left r hN)
  have lift (M : S) (X : P) : ∃ Y : P, p^2 • Y.val = M.val *ᵥ X.val := by
    obtain ⟨y, hy, eq⟩ :=
      scaled_surface_small D c a b p v w L (r*N) 2 hj M.property X.val
    exact ⟨⟨y, hy⟩, eq⟩
  choose f hf using lift
  have cancel (Y Z : P) (e : p^2 • Y.val = p^2 • Z.val) : Y = Z := by
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (pow_ne_zero 2 hp) (congrFun e i)
  let T (M : S) : Module.End R P :=
    { toFun := f M
      map_add' := by
        intro X Y
        apply cancel
        change p^2 • (f M (X + Y)).val = p^2 • ((f M X).val + (f M Y).val)
        rw [hf, smul_add, hf, hf]
        exact mulVec_add M.val X.val Y.val
      map_smul' := by
        intro z X
        apply cancel
        change p^2 • (f M (z • X)).val = p^2 • (z • (f M X).val)
        rw [hf, smul_comm (p^2) z, hf]
        exact mulVec_smul _ _ _ }
  let Φ : S →ₗ[R] Module.End R P :=
    { toFun := T
      map_add' := by
        intro M N'
        apply LinearMap.ext
        intro X
        apply cancel
        change p^2 • (f (M + N') X).val = p^2 • ((f M X).val + (f N' X).val)
        rw [hf, smul_add, hf, hf]
        exact add_mulVec M.val N'.val X.val
      map_smul' := by
        intro z M
        apply LinearMap.ext
        intro X
        apply cancel
        change p^2 • (f (z • M) X).val = p^2 • (z • (f M X).val)
        rw [hf, smul_comm (p^2) z, hf]
        exact smul_mulVec _ _ _ }
  refine ⟨Φ, hf, ?_⟩
  intro Ψ hΨ
  apply LinearMap.ext
  intro M
  apply LinearMap.ext
  intro X
  exact cancel _ _ ((hΨ M X).trans (hf M X).symm)

end Q473Plus.Surface
