import FieldFrame11

namespace Q473Plus.Lie.Primes
open Matrix

variable {F N J R V : Type} [Field F] [CharZero F] [Fintype N] [DecidableEq N]
    [Fintype J] [AddCommGroup R] [Module F R] [AddCommGroup V] [Module F V]

/-- Both transition matrices come from the identity on the same space.
Only the integral matrices of the original action on basis vectors are needed. -/
theorem fieldCover12 (ρ : R →ₗ[F] Module.End F V) (b : Module.Basis J F R)
    (B C : Module.Basis N F V) (H : J → Matrix N N ℤ)
    (orig : ∀ s, LinearMap.toMatrix B B (ρ (b s)) = (H s).map (Int.castRingHom F))
    (E : Subalgebra ℂ (Matrix N N ℂ))
    (betti : ∀ s, (H s).map (Int.castRingHom ℂ) ∈ E) :
    let P := LinearMap.toMatrix B C (LinearMap.id : V →ₗ[F] V)
    let Q := LinearMap.toMatrix C B (LinearMap.id : V →ₗ[F] V)
    let A := Set.range (fun x => LinearMap.toMatrix C C (ρ x))
    Q * P = 1 ∧
    (∀ z ∈ A, ∃ c : J → F,
      Q * z * P = ∑ s, c s • (H s).map (Int.castRingHom F)) ∧
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ z ∈ A, j.mapMatrix (Q * z * P) ∈
        Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ))) := by
  intro P Q A
  have inv : Q * P = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp]
    simp
  have moved (s : J) : LinearMap.toMatrix C C (ρ (b s)) =
      P * (H s).map (Int.castRingHom F) * Q := by
    rw [← orig s]
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simp
  have cover : ∀ z ∈ A, ∃ c : J → F,
      z = ∑ s, c s • (P * (H s).map (Int.castRingHom F) * Q) := by
    rintro z ⟨x, rfl⟩
    refine ⟨fun s => b.repr x s, ?_⟩
    have h := congrArg (fun y => LinearMap.toMatrix C C (ρ y)) (b.sum_repr x)
    simpa only [map_sum, map_smul, moved] using h.symm
  exact ⟨inv, fieldFrame_loc11 H P Q inv A cover,
    fieldFrame_compare11 H P Q inv A cover E betti⟩

end Q473Plus.Lie.Primes
