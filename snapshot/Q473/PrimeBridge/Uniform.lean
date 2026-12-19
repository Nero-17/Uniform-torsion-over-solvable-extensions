import Q473.PrimeBridge.Catalog
import Q473.ModelBridge.Assembly

/-! A single prime bound independent of the solvable length and the member
of the family. Only the integral data for individual varieties are given. -/
namespace Q473.PrimeBridge

open Q473.ModelBridge Q473.Rank

universe u

theorem uniform_prime_bound_of_geometric_family
    {g : ℕ} {ι : Type u} {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (h : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun r : R i => matrixAction (ρ i) (h i) r))
    (C : ℕ) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
      (τ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)),
      GeometricFamily ρ C τ →
      ∀ x : Fin (2*g) → ZMod p, x ≠ 0 → ∀ d : ℕ,
        (∀ u ∈ Subgroup.derivedSeries G d, (τ u).mulVec x = x) → p ≤ B := by
  obtain ⟨T, fin, j, hrep, hsplit⟩ := finite_split_models ρ h s hs rings jz geom
  letI : Fintype T := fin
  obtain ⟨B, hB⟩ := uniform_prime_bound (g := g)
    (S := fun t => Fin (Module.finrank ℤ (R (j t))))
    (fun t => basisMatrices ρ h (j t)) hsplit C
  refine ⟨B, ?_⟩
  intro p hp G _ _ τ hf
  exact hB p G τ (stableQuotients_of_models ρ h j hrep C τ hf)

end Q473.PrimeBridge
