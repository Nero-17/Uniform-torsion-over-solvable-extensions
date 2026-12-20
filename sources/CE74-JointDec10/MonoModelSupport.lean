import MonoModelAmbient
import Q473Plus.Effect.ColemanCatalog
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank

open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem monoModelSupport {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
      (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b)) :

    let families := fun a b => colemanFamily count a b
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    Supported g d (primeCutoff C D g d) := by
  exact two_slice_prime_supported analytic ss poincare quotients
    (fourthRank (fun m _ => 4*m^2)) (fourthTables (metricTables count))
    (monoModelAmbient analytic ss count positive) cube

#print axioms monoModelSupport
end Q473Plus.Effect.RankTables
