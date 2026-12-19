import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Q473Plus.Effect

/-- Restriction to a nondegenerate model gives the complete linear system.
The Hilbert polynomial supplies the Euler characteristic of the hyperplane
bundle. Scaling for the divisor and vanishing on the abelian variety are
the geometric inputs. -/
theorem complete_of_hyperplane
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    {N a : ℕ} (hN : 0 < N) (chi : ℕ → ℤ)
    (scaling : ∀ m : ℕ, chi m = (m : ℤ)^a * chi 1)
    (hilbert : chi (2*N) = ((2*N : ℕ) : ℤ)^a)
    (vanishing : (Module.finrank k W : ℤ) = chi (2*N))
    (ambient : Module.finrank k V = (2*N)^a)
    (restriction : V →ₗ[k] W) (nondegenerate : Function.Injective restriction) :
    chi 1 = 1 ∧ Function.Bijective restriction := by
  have hn : (2*N : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hN)
  have hp : ((2*N : ℕ) : ℤ)^a ≠ 0 := pow_ne_zero _ (Int.ofNat_ne_zero.mpr hn)
  constructor
  · apply mul_left_cancel₀ hp
    rw [← scaling, hilbert, mul_one]
  · have heq : Module.finrank k V = Module.finrank k W := by
      rw [ambient]
      apply Int.ofNat_inj.mp
      rw [vanishing, hilbert, Nat.cast_pow]
    exact ⟨nondegenerate, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp nondegenerate⟩

end Q473Plus.Effect

