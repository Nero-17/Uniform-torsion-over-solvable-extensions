import Mathlib

namespace Q473.Action1264

variable {a N : ℕ} [NeZero N] {T G : Type*} [AddCommGroup T]
  [Module (ZMod N) T] [Group G]

theorem matrix_action (b : Module.Basis (Fin (2 * a)) (ZMod N) T)
    (ρ : G →* (T ≃ₗ[ZMod N] T)) :
    ∃ φ : G →* Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N),
      (∀ g, (φ g).val = LinearMap.toMatrixAlgEquiv b (ρ g).toLinearMap) ∧
      (∀ g, g ∈ φ.ker ↔ ∀ t : T, ρ g t = t) := by
  let E := LinearMap.toMatrixAlgEquiv b
  let F : G →* Module.End (ZMod N) T :=
    { toFun := fun g => (ρ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  let A : G →* Matrix (Fin (2 * a)) (Fin (2 * a)) (ZMod N) :=
    { toFun := fun g => E (F g)
      map_one' := by rw [map_one, map_one]
      map_mul' := by intro g h; rw [map_mul, map_mul] }
  let φ : G →* Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N) :=
    { toFun := fun g => ⟨A g, A (g⁻¹),
        by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := by
        apply Units.ext
        exact map_one A
      map_mul' := by
        intro g h
        apply Units.ext
        exact map_mul A g h }
  refine ⟨φ, fun _ => rfl, ?_⟩
  intro g
  change φ g = 1 ↔ _
  constructor
  · intro hg t
    have he : E (F g) = 1 := congrArg (fun u : Matrix.GeneralLinearGroup
      (Fin (2 * a)) (ZMod N) => u.val) hg
    have hf : F g = 1 := E.injective (he.trans (map_one E).symm)
    exact DFunLike.congr_fun hf t
  · intro h
    have hf : F g = 1 := by
      apply LinearMap.ext
      intro t
      exact h t
    apply Units.ext
    change E (F g) = 1
    rw [hf, map_one]

end Q473.Action1264
