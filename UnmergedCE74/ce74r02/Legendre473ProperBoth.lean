import Legendre473ProperCoordinates
import Legendre473ProperSwap

open MvPolynomial HomogeneousLocalization
namespace Q473Plus.Effect.RankTables
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => homogeneousSubmodule (Fin 2) ℚ

def legendre473_chart_zero_equiv : Away G (X 0) ≃+* Polynomial ℚ :=
  legendre473_swap_equiv.trans legendre473_chart_equiv

theorem legendre473_chart_one_X :
    legendre473_chart_equiv
      (Away.mk G (show X 1 ∈ G 1 from isHomogeneous_X _ _) 1 (X 0)
        (by rw [one_smul]; exact isHomogeneous_X _ _)) = Polynomial.X := by
  change legendre473_chart _ = _
  rw [legendre473_chart_mk]
  simp [legendre473_dehom]

theorem legendre473_chart_zero_X :
    legendre473_chart_zero_equiv
      (Away.mk G (show X 0 ∈ G 1 from isHomogeneous_X _ _) 1 (X 1)
        (by rw [one_smul]; exact isHomogeneous_X _ _)) = Polynomial.X := by
  rw [legendre473_chart_zero_equiv, RingEquiv.trans_apply, legendre473_swap_ratio]
  exact legendre473_chart_one_X

private theorem localization_ratio (i j : Fin 2) :
    Away.isLocalizationElem (show X i ∈ G 1 from isHomogeneous_X _ _)
      (show X j ∈ G 1 from isHomogeneous_X _ _) =
    Away.mk G (show X i ∈ G 1 from isHomogeneous_X _ _) 1 (X j)
      (by rw [one_smul]; exact isHomogeneous_X _ _) := by
  apply (HomogeneousLocalization.ext_iff_val _ _).2
  unfold Away.isLocalizationElem
  rw [Away.val_mk, Away.val_mk, pow_one]

theorem legendre473_chart_zero_localization_X :
    legendre473_chart_zero_equiv (Away.isLocalizationElem
      (show X 0 ∈ G 1 from isHomogeneous_X _ _)
      (show X 1 ∈ G 1 from isHomogeneous_X _ _)) = Polynomial.X := by
  rw [localization_ratio, legendre473_chart_zero_X]

theorem legendre473_chart_one_localization_X :
    legendre473_chart_equiv (Away.isLocalizationElem
      (show X 1 ∈ G 1 from isHomogeneous_X _ _)
      (show X 0 ∈ G 1 from isHomogeneous_X _ _)) = Polynomial.X := by
  rw [localization_ratio, legendre473_chart_one_X]

end
end Q473Plus.Effect.RankTables
