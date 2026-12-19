import Q473.ModelBridge.Coordinates

/-! The coefficients for every scalar extension come from the same integer array. -/

namespace Q473.ModelBridge

open Q473.Rank

variable {R H : Type*} [Ring R] [AddCommGroup H] [Module.Free ℤ R] [Module.Finite ℤ R]
  {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]

/-- A single integral array works simultaneously for every source and target ring. -/
theorem matrixAction_integralBlockAction_coefficients
    (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ)) (blocks : I → I → R) :
    ∃ z : I → I → Fin (Module.finrank ℤ R) → ℤ,
      (∀ i j, ∑ s, z i j s • Module.finBasis ℤ R s = blocks i j) ∧
      ∀ {O k : Type} [CommRing O] [CommRing k] (φ : O →+* k)
        (x : I × N → k) (p : I × N),
        integralBlockAction (fun s => matrixAction ρ h (Module.finBasis ℤ R s)) φ
          (fun i j s => (z i j s : O)) x p =
            ∑ q : I × N, (matrixAction ρ h (blocks p.1 q.1) p.2 q.2 : k) * x q := by
  choose z hz using fun i j => finBasis_generates R (blocks i j)
  refine ⟨z, hz, ?_⟩
  intro O k _ _ φ x p
  rw [integralBlockAction_apply]
  apply Finset.sum_congr rfl
  intro q _
  have he : φ ∘ (fun s => (z p.1 q.1 s : O)) = (fun s => (z p.1 q.1 s : k)) := by
    funext s
    exact map_intCast φ _
  rw [he, ← linComb_of_integral_coefficients k (matrixAction ρ h) (Module.finBasis ℤ R)
    (blocks p.1 q.1) (z p.1 q.1) (hz p.1 q.1) p.2 q.2]

/-- In particular one may keep coefficients in the valuation ring even
when the vectors have entries in its fraction field. -/
theorem matrixAction_integralBlockAction_map {O k : Type} [CommRing O] [CommRing k]
    (φ : O →+* k) (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ))
    (blocks : I → I → R) :
    ∃ c : I → I → Fin (Module.finrank ℤ R) → O, ∀ x : I × N → k, ∀ p : I × N,
      integralBlockAction (fun s => matrixAction ρ h (Module.finBasis ℤ R s)) φ c x p =
        ∑ q : I × N, (matrixAction ρ h (blocks p.1 q.1) p.2 q.2 : k) * x q := by
  obtain ⟨z, _, hz⟩ := matrixAction_integralBlockAction_coefficients ρ h blocks
  exact ⟨fun i j s => (z i j s : O), hz φ⟩

end Q473.ModelBridge
