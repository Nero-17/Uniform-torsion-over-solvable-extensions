import Q473Plus.Effect.ChartDegreeRelations
import Q473Plus.Effect.ChartNormal
import Q473Plus.Effect.ChartDimension
import Q473Plus.Effect.ConeDegree
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {r a d q : ℕ}

theorem chart_coordinate_move
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (code : (Fin q → Fin a) → ℕ) (inj : Function.Injective code)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (dim : finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q = a)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    ∃ v, chartNormal code (degreeRelations L (Ideal.map (framePull 1 f).toRingHom P)) v := by
  apply chart_normal_exists code inj
  apply chart_quotient_finrank
  rw [degreeRelations_finrank,← framePull_hilbert f P d,Fintype.card_fin]
  exact dim

end Q473Plus.Effect.Atlas.Query

