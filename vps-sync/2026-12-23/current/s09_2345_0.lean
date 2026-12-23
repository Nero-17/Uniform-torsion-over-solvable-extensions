import Q473Plus.Lie.PrincipalProduct

namespace Q473Plus.Lie.Primes

open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety
  Q473.DepthBridge Q473.Rank Q473.GroupTheory

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]

/-- Descend the full inverse image of the specified finite subgroup W.
The degree and the doubled product dimension belong to the same entry
that provides the quotient maps at level k. -/
theorem levelTwoQuotient2345
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (T : ∀ i, TorusAction i (ρ i))
    (comparison : IntegralComparison) (quotients : HasFiniteQuotients)
    (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2*g) (k : ℕ) (hk : 0 < k)
    (W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k))) :
    letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    let S : Set ↥(padicLattice p (Fin r × Fin (2*g))) :=
      {x | padicReduction p (Fin r × Fin (2*g)) k x ∈ W}
    (∀ z ∈ principalTwo p (2*g)
      (LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)).range,
      Set.MapsTo (z • ·) S S) →
    ∃ j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)),
      r*g ≤ 2*g^2 ∧ Module.finrank ℚ j.K ≤ d*p^(2*(2*g)^2) ∧
      j.variety.dim ≤ 2*(2*g^2) ∧ ActualQuotient j.variety (ρ i) c S k (r*g) := by
  intro S stable
  obtain ⟨j, hj⟩ := principalTwo_actual ρ T comparison quotients i p c r hr hr' k hk S
    ⟨W, fun _ => Iff.rfl⟩ stable
  refine ⟨j, ?_, j.degree, j.dimension, hj⟩
  rw [pow_two, ← mul_assoc]
  exact Nat.mul_le_mul_right g hr'

end Q473Plus.Lie.Primes
