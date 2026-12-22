import TowerVol24Growth
open Module
namespace Q473Plus.Cad

theorem tower_vol24_descent
    {D H Twist R Sec : Type} [Fintype D]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup Twist] [Module ℂ Twist] [FiniteDimensional ℂ Twist]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup Sec] [Module ℂ Sec] [FiniteDimensional ℂ Sec]
    (coordinates : Sec →ₗ[ℂ] (D → Twist)) (hi : Function.Injective coordinates)
    (restrict : Twist →ₗ[ℂ] R) (untwist : LinearMap.ker restrict →ₗ[ℂ] H)
    (hu : Function.Injective untwist) :
    finrank ℂ Sec ≤ Fintype.card D * (finrank ℂ H + finrank ℂ R) := by
  classical
  have h : finrank ℂ Twist ≤ finrank ℂ H + finrank ℂ R := by
    calc
      _ = finrank ℂ (LinearMap.ker restrict) + finrank ℂ (LinearMap.range restrict) := by
        rw [Nat.add_comm, restrict.finrank_range_add_finrank_ker]
      _ ≤ _ := Nat.add_le_add (LinearMap.finrank_le_finrank_of_injective hu)
        (Submodule.finrank_le _)
  calc
    _ ≤ Fintype.card D * finrank ℂ Twist := by
      simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective hi
    _ ≤ _ := Nat.mul_le_mul_left _ h

#print axioms tower_vol24_descent
end Q473Plus.Cad
