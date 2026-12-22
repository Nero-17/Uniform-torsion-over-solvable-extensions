import Q473Plus.Effect.ChartNormal
import Q473Plus.Effect.ChartProjection
import Q473Plus.Effect.ChartDegreeRelations
import Q473Plus.Effect.ChartPolynomial

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem chart_truncate {I J K : Type} [Field K] [Fintype I] [DecidableEq I] {d q : ℕ}
    (L : (I → K) ≃ₗ[K] ↥(homogeneousSubmodule J K d)) (P : Ideal (MvPolynomial J K))
    (code : (Fin q → I) → ℕ) (v : I → I → K)
    (hv : chartNormal code (degreeRelations L P) v) :
    Ideal.span (↑(P.restrictScalars K ⊓ homogeneousSubmodule J K d) : Set (MvPolynomial J K)) =
      Ideal.span (Set.range fun i => (L (Pi.single i 1)).val -
        ∑ j, v i j • (L (Pi.single j 1)).val) := by
  obtain ⟨pick,a,hi,_,ha,he⟩ := hv
  have eq : v = chartProjection pick a := funext he
  have hp (i : I) : (degreeRelations L P).mkQ (chartProjection pick a i) =
      (degreeRelations L P).mkQ (Pi.single i 1) := by
    simp only [chartProjection, map_sum, map_smul]
    exact ha i
  rw [← degreeRelations_image L P, eq]
  exact chart_polynomial ((homogeneousSubmodule J K d).subtype.comp L.toLinearMap)
    (degreeRelations L P) (chartProjection pick a)
    (chartProjection_span (degreeRelations L P) pick a hp hi)

end Q473Plus.Effect.Atlas.Query


