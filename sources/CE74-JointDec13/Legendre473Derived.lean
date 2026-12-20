import ExactJoinTerminal19PowerPoints

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main Q473.Fields Q473.ModelBridge

theorem terminal19_power_closed_derived_fixes
    {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {g : ℕ} (P : FinitePower A g)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    {h m : ℕ} (hm : m ≤ 2 ^ h)
    (σ : Gal K)
    (hσ : σ ∈ (Subgroup.derivedSeries
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure)
    (x : P.variety.Points) (hx : (2 ^ m : ℕ) • x = 0) : σ • x = x := by
  have hx' : x ∈ division P.variety.Points (2 ^ (2 ^ h)) := by
    change (2 ^ (2 ^ h) : ℕ) • x = 0
    obtain ⟨k, hk⟩ := pow_dvd_pow (2 : ℕ) hm
    rw [hk, mul_comm, mul_smul, hx, smul_zero]
  rw [← Terminal19Fields.layer_fixingSubgroup_eq K h] at hσ
  exact (terminal19_division_fixed P.variety (terminal19_power_two P base) h hx').1 σ hσ

end Q473Plus.Lie
