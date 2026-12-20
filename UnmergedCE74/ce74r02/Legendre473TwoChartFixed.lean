import Legendre473TwoChartIff
import Legendre473BaseCoordinates

namespace Q473.Legendre473

open Q473Plus.Lie

open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem chart_two_descends {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (p : Option (FinitePoint K)) (ht : (2 : ℕ) • pointEquiv K p = 0) :
    ∃ q : Option (FinitePoint ℚ),
      Option.map (FinitePoint.map (algebraMap ℚ K)) q = p := by
  cases p with
  | none => exact ⟨none, rfl⟩
  | some p =>
    obtain ⟨hy, hx⟩ := (chart_two_iff p).mp ht
    rcases hx with hx | hx | hx
    · refine ⟨some ⟨(0, 0), by norm_num⟩, ?_⟩
      apply congrArg some
      apply Subtype.ext
      exact Prod.ext ((map_zero (algebraMap ℚ K)).trans hx.symm) ((map_zero (algebraMap ℚ K)).trans hy.symm)
    · refine ⟨some ⟨(1, 0), by norm_num⟩, ?_⟩
      apply congrArg some
      apply Subtype.ext
      exact Prod.ext ((map_one (algebraMap ℚ K)).trans hx.symm) ((map_zero (algebraMap ℚ K)).trans hy.symm)
    · refine ⟨some ⟨(3, 0), by norm_num⟩, ?_⟩
      apply congrArg some
      apply Subtype.ext
      apply Prod.ext
      · change algebraMap ℚ K 3 = p.val.1
        rw [map_ofNat, hx]
      · change algebraMap ℚ K 0 = p.val.2
        rw [map_zero, hy]

theorem chart_two_fixed {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (p : Option (FinitePoint K)) (ht : (2 : ℕ) • pointEquiv K p = 0)
    (σ : K ≃ₐ[ℚ] K) :
    Option.map (FinitePoint.map σ.toRingEquiv.toRingHom) p = p := by
  obtain ⟨q, rfl⟩ := chart_two_descends p ht
  cases q with
  | none => rfl
  | some q =>
    apply congrArg some
    apply Subtype.ext
    exact Prod.ext (σ.commutes q.val.1) (σ.commutes q.val.2)

end Q473.Legendre473


