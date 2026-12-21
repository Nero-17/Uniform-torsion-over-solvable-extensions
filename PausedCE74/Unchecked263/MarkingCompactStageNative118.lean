import Mathlib
namespace Q473Plus.Cad

theorem compact_stage118 {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ]
    (tower : ℕ → Subgroup Δ) (b : ℕ) (H₀ : Subgroup Δ) (U₀ : ℕ → Subgroup Δ)
    (compactH : IsCompact (H₀ : Set Δ)) (closedU : ∀ n, IsClosed (U₀ n : Set Δ))
    (memHU : ∀ n x, x ∈ tower n ↔ ∃ h ∈ H₀, h⁻¹ * x ∈ U₀ n) :
    CompactSpace (tower b) := by
  have eq : (tower b : Set Δ) = (fun z : Δ × Δ => z.1 * z.2) ''
      ((H₀ : Set Δ) ×ˢ (U₀ b : Set Δ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,hh,hu⟩ := (memHU b x).mp hx
      exact ⟨(h,h⁻¹*x),⟨hh,hu⟩,mul_inv_cancel_left h x⟩
    · rintro ⟨⟨h,u⟩,⟨hh,hu⟩,rfl⟩
      apply (memHU b _).mpr
      refine ⟨h,hh,?_⟩
      change h⁻¹ * (h * u) ∈ U₀ b
      rwa [inv_mul_cancel_left]
  apply (isCompact_iff_compactSpace (s := (tower b : Set Δ))).mp
  rw [eq]
  exact (compactH.prod (closedU b).isCompact).image (continuous_fst.mul continuous_snd)

#print axioms compact_stage118
end Q473Plus.Cad
