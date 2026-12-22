import Q473Plus.Effect.FourthPrime
import Q473Plus.Effect.SupportedOrder
import Q473Plus.Effect.HomologyTorsion

open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix

theorem marked_prime {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference) (i : Member g d) :
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ Q473Plus.Lie.primeCutoff C D g d := by
  intro rank tables families ranks slices D C
  refine supported_to_order (B := Q473Plus.Lie.primeCutoff C D g d) ?_ i
  refine fourth_power_supported analytic ss poincare quotients rank tables ?_ cube
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  apply all_metric_tables comparison ss count
  intro a b j hj
  obtain ⟨B,hB,P,W,data⟩ := positive a b j hj
  refine ⟨B,hB,P,W,?_⟩
  have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
  obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
  exact homology_tables comparison.integral hm L e hs count (d := b) hcard f inj adj tr res point polar

end Q473Plus.Effect.RankTables

