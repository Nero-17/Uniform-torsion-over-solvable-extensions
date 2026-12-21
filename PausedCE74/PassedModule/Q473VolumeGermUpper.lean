import Q473VolumeThickJump

open Module
namespace Q473Plus.Cad

theorem volumeGermUpperOfKernel
    {V W H Z : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (t : V →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (support : LinearMap.ker principal →ₗ[ℂ] Z) (h : Function.Injective support) :
    (finrank ℂ V : ℝ) - (finrank ℂ W : ℝ) ≤
      (d : ℝ) * finrank ℂ H + finrank ℂ Z := by
  rw [volumeThickJump t onto]
  have hker := LinearMap.finrank_le_finrank_of_injective h
  have hrange := (LinearMap.range principal).finrank_le
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hrange
  have bound := Nat.add_le_add hrange hker
  rw [principal.finrank_range_add_finrank_ker] at bound
  exact_mod_cast bound

end Q473Plus.Cad
