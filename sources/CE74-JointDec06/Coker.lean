import Q473Plus.Lie.QuotientSandwich

namespace Q473Plus.Lie.Nearby

theorem coker_degree_lift {R X Y : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (α : X →ₗ[R] Y) (ℓ a b : ℕ)
    (order : Nat.card (Y ⧸ α.range) = ℓ ^ a) (le : a ≤ b) :
    ∀ y : Y, ∃ x, α x = (ℓ : R)^b • y := by
  intro y
  have hz : Nat.card (Y ⧸ α.range) • (α.range.mkQ y) = 0 := by
    exact card_nsmul_eq_zero'
  rw [order] at hz
  have hm : (ℓ ^ a : ℕ) • y ∈ α.range := by
    apply (Submodule.Quotient.mk_eq_zero α.range).mp
    change α.range.mkQ ((ℓ ^ a : ℕ) • y) = 0
    rw [map_nsmul]
    exact hz
  obtain ⟨x, hx⟩ := hm
  refine ⟨(ℓ : R)^(b-a) • x, ?_⟩
  rw [map_smul, hx, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow,
    ← mul_smul, ← pow_add, Nat.sub_add_cancel le]

end Q473Plus.Lie.Nearby
