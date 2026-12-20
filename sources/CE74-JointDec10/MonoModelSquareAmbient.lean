import MonoModelPower
import MonoModelTwoEntry
import ExactJoinFinite19Output
import Q473Plus.Effect.ColemanCatalog
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem monoModelSquareAmbient {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
      (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (S : BinaryProduct P.variety P.variety)
        (T : BinaryProduct S.variety S.variety),
        fixedTableCoverage T.variety count b) :
    ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
      (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
  intro a b hab j

  refine monoModelTwoEntry analytic ss count
    (fun X => fixedTableCoverage X count b) a b j ?_ (fun _ _ h => h)
  intro h
  obtain ⟨B,hB,P,S,T,data⟩ := positive a b hab j h
  exact ⟨B,hB,P,Payload.monoModelFourthPower S T,data⟩

#print axioms monoModelSquareAmbient
end Q473Plus.Effect.RankTables
