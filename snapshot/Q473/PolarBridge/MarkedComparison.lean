import Q473.PolarBridge.BettiComparison
import Q473.PolarBridge.GeometricMatrix
import Q473.PolarBridge.LevelReduction
import Q473.PolarBridge.LevelCoordinates
import Q473.PolarBridge.ActualTorsion
import Q473.PolarBridge.WeilPair

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K U L : Type} [Field K] [Field U] [Field L] [Algebra U L]
    {X : AbelianVariety K} {F : IntermediateField K (AlgebraicClosure K)}
    [StarRing ↥(fixedEndRing X F)] [StarRing ↥(geometricEndRing X)]
    {N u : ℕ} {Y : Type*}

/-- The level module used to define the field also supplies the fourfold
markings. Both the reduction and the two-column action are fixed here. -/
structure MarkedComparison (Y : Type*) (B : BettiComparison ↥(fixedEndRing X F) N)
    (T : LevelCoordinates U L N u) [Module ↥(fixedEndRing X F) T.T] where
  torsion : ActualTorsion X F T.T
  pairing : letI := torsion.pairModule
    WeilForm ↥(fixedEndRing X F) (T.T × T.T) (ZMod (3 ^ u))
  valid : letI := torsion.pairModule
    ValidData Y (T.T × T.T) (ZMod (3 ^ u)) (LevelReduction.M N)
      ↥F.fixingSubgroup B.realAction pairing.pair
      (LevelReduction.red (u := u) T.basis) torsion.σ
  matrices : letI := torsion.pairModule
    GeometricMatrices valid

variable {B : BettiComparison ↥(fixedEndRing X F) N}
    {T : LevelCoordinates U L N u} [Module ↥(fixedEndRing X F) T.T]

def MarkedComparison.moduli (D : MarkedComparison Y B T) (hu : 0 < u)
    (hstar : ∀ x, includeMap X F (star x) = star (includeMap X F x)) :
    ModuliData Y B.realAction := by
  letI := D.torsion.pairModule
  have hG (x : T.T × T.T) : (3 : ℕ) ^ u • x = 0 :=
    Prod.ext (T.killed x.1) (T.killed x.2)
  have hV (x : ZMod (3 ^ u)) : (3 : ℕ) ^ u • x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact D.valid.toModuliData hu hG hV (LevelReduction.basis N)
    (LevelReduction.ker (u := u) T.basis) D.pairing.scale D.pairing.bil D.pairing.pull
    D.torsion.rational (D.matrices.descend hstar)

theorem MarkedComparison.moduli_level (D : MarkedComparison Y B T) (hu : 0 < u)
    (hstar : ∀ x, includeMap X F (star x) = star (includeMap X F x)) :
    (D.moduli hu hstar).u = u := rfl

end Q473.PolarBridge
end
