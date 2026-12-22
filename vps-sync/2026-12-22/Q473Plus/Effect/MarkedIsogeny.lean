import Q473Plus.Effect.MetricIsogeny
import Q473Plus.Effect.CubeTorsion
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport

open Q473.Polar Coleman Matrix
theorem marked_isogeny_degree (ss : GroundSemisimplicity) (analytic : GeometricUniformisation)
    (cube : CubeMinimaReference)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    {g d : ℕ} {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K) (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (hP : P.variety.dim ≤ 2*g) (ha : A.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d) := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  apply metric_isogeny_degree comparison ss analytic (volume_of_cube cube) count _ milne hd P hP ha f hf
  intro a b j hj
  obtain ⟨B,hB,P,W,data⟩ := positive a b j hj
  refine ⟨B,hB,P,W,?_⟩
  have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
  obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
  exact homology_tables comparison.integral hm L e hs count (d := b) hcard f inj adj tr res point polar
end Q473Plus.Effect.RankTables
