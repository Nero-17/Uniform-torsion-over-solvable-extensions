import HilbertTheta

namespace Q473Plus.Effect.Payload

/-- In additive Picard notation the Poincare power is independent of
the symmetric lift. Applying the translation-difference homomorphism
gives the geometric-point identity used by hilbert_theta_principal. -/
theorem hilbert_poincare_power {Pic A Dual : Type*}
    [AddCommGroup Pic] [AddCommGroup A] [AddCommGroup Dual]
    (N : ℕ) (theta other poincare : Pic)
    (torsion : (2 : ℕ) • (other - theta) = 0)
    (square : poincare = (4 : ℕ) • theta - (2 : ℕ) • theta)
    (translation : Pic →+ (A →+ Dual)) (principal : A ≃+ Dual)
    (represents : ∀ x, translation theta x = principal x) :
    N • poincare = (2*N) • theta ∧
    N • poincare = (2*N) • other ∧
    ∀ x : A, principal ((2*N) • x) = translation (N • poincare) x := by
  have double : (2 : ℕ) • other = (2 : ℕ) • theta := by
    rw [smul_sub] at torsion
    exact sub_eq_zero.mp torsion
  have power : N • poincare = (2*N) • theta := by
    rw [square, show (4 : ℕ) = 2 + 2 from rfl, add_smul, add_sub_cancel_right,
      ← mul_smul, Nat.mul_comm N 2]
  refine ⟨power, ?_, ?_⟩
  · rw [power, Nat.mul_comm 2 N, mul_smul, mul_smul, double]
  · intro x
    rw [power, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, represents]

end Q473Plus.Effect.Payload
