import Mathlib

namespace Q473.S05.FieldBound

open Module

/-- Paper lines 1296–1302. The geometric inputs are a symplectic pair
with prescribed Weil value, rationality of the pairing on L-points,
and the action in a basis of X[N]. The coordinates generate L over K,
expressed by their separating K-automorphisms. -/
theorem torsionFieldBound
    (m d N : ℕ) [NeZero N]
    (K L Ω : Type*) [Field K] [Field L] [Field Ω]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra ℚ Ω]
    [Algebra K L] [IsScalarTower ℚ K L]
    [FiniteDimensional ℚ K] [FiniteDimensional K L] [IsGalois K L]
    (hK : finrank ℚ K ≤ d)
    (ι : L →ₐ[ℚ] Ω) (ζ : Ω) (_hζ : IsPrimitiveRoot ζ N)
    (T I : Type*) (coord : T → I → L)
    (weil : T → T → L) (P Q : T) (hsymp : ι (weil P Q) = ζ)
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod N))
    (action : Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod N) → T → T)
    (equivariance : ∀ σ : L ≃ₐ[K] L, ∀ x i,
      σ (coord x i) = coord (action (ρ σ) x) i)
    (generates : ∀ σ τ : L ≃ₐ[K] L,
      (∀ x i, σ (coord x i) = τ (coord x i)) → σ = τ) :
    IntermediateField.adjoin ℚ ({ζ} : Set Ω) ≤ ι.fieldRange ∧
    finrank ℚ L ≤ d * Nat.card (Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod N)) := by
  constructor
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have he : z = ζ := hz
    exact ⟨weil P Q, hsymp.trans he.symm⟩
  · have hinj : Function.Injective ρ := by
      intro σ τ h
      apply generates
      intro x i
      rw [equivariance σ, equivariance τ, h]
    rw [← Module.finrank_mul_finrank ℚ K L]
    apply Nat.mul_le_mul hK
    rw [← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective ρ hinj

end Q473.S05.FieldBound
