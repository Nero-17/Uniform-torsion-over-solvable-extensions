import Mathlib

namespace Q473Plus.Cad

theorem idem_padic_finite (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) := by
  change Finite (IsLocalRing.ResidueField ℤ_[p])
  exact Finite.of_injective (PadicInt.residueField (p := p))
    (PadicInt.residueField (p := p)).injective

theorem idem_padic_jacobson (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal ℤ_[p] ≤ Ideal.jacobson ⊥ :=
  IsLocalRing.maximalIdeal_le_jacobson ⊥

end Q473Plus.Cad
