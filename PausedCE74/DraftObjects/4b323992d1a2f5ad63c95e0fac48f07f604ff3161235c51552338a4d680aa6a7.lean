import QuotientActionDisc24
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix

theorem quotient_action_unit24 {n d p : ℕ} (hp : p.Prime) (a : ℕ)
    {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin d → R)
    (A : Fin d → Matrix (Fin n) (Fin n) (ZMod (p^a)))
    (act : ∀ j h, A j *ᵥ (fun i => (b h i : ZMod (p^a))) =
      (fun i => (b (ρ (x j) h) i : ZMod (p^a))))
    (good : ¬ (p : ℤ) ∣ (integralTraceGram12 (fun i => matrixAction ρ b (x i))).det) :
    IsUnit (integralTraceGram12 A) := by
  rw [Matrix.isUnit_iff_isUnit_det, quotient_action_disc24 p a ρ b x A act]
  let D := (integralTraceGram12 (fun i => matrixAction ρ b (x i))).det
  have h : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    apply good
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hd))
  have hu : IsUnit (D.natAbs : ZMod (p^a)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (h.pow_left a).symm
  change IsUnit (D : ZMod (p^a))
  rcases le_total 0 D with hD | hD
  · simpa [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hD] using hu
  · simpa [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hD] using hu

end Q473Plus.Effect.RankTables
