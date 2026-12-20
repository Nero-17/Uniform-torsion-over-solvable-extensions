import ExactJoinEnd19Models
import TowerEnd24Cube
import Q473Plus.Effect.FullModelOutput
import Q473Plus.Effect.RightLattices
import MetricIsogenyLink
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem audit08_homology {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : coordinateCubeMinima24) (count : ℕ → ℕ → ℕ)
    (models : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        B.dim = j.variety.dim ∧ fixedTableCoverage W.variety count d) :
    let rankCap := fourthRank (fun m _ => 4*m^2) (2*g) d
    let catalog := fourthTables (metricTables count) (2*g) d
    ∀ j : ProductEntry g d, ∀ σ : j.K →+* ℂ,
    ∃ (ι : AlgebraicClosure j.K →+* ℂ)
      (e : j.variety.ComplexPoints ι ≃+ (Fin (2*j.variety.dim) → Additive Circle))
      (ρ : productOrder j →+* Matrix (Fin (2*j.variety.dim)) (Fin (2*j.variety.dim)) ℤ),
      (∀ x, ι (algebraMap j.K (AlgebraicClosure j.K) x) = σ x) ∧
      (letI := j.variety.analyticTopology ι; Continuous e ∧ Continuous e.symm) ∧
      Function.Injective ρ ∧
      (∀ (f : productOrder j) (x : j.variety.Points) a,
        e (j.variety.toComplex ι (f.val x)) a = ∑ b, ρ f a b • e (j.variety.toComplex ι x) b) ∧
      ∃ k, ∃ D : Coordinates (1 : productOrder j) k, ∃ Y : Actions k (2*j.variety.dim),
        ((⟨k,regularCoefficients D⟩ : Σ m, ProductTable m),2*j.variety.dim,ActionBlock.encodeAction Y) ∈
          homologyPairs ((cornerCatalog rankCap catalog).sup Sigma.fst) g
            (tableSlice (cornerCatalog rankCap catalog)) ∧
        ∃ B : (Fin (2*j.variety.dim) → ℤ) ≃+ (Fin (2*j.variety.dim) → ℤ),
          ∀ (v : Fin k → ℤ) x, B (ρ (∑ i, v i • basisElement D i) *ᵥ x) = (∑ i, v i • Y i) *ᵥ B x := by
  intro rankCap catalog j σ
  obtain ⟨ι,e,ρ,hι,he,hρ,hact,k,D,Y,hit,B,hB⟩ :=
    (full_metric_models_end19 (g := g) (d := d) analytic ss
      (towerEnd24_cube_reference cube) count models).1 j σ
  refine ⟨ι,e,ρ,hι,he,hρ,hact,k,D,Y,hit,B,?_⟩
  intro v x
  rw [map_sum, Matrix.sum_mulVec, map_sum, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, Matrix.smul_mulVec, map_zsmul, Matrix.smul_mulVec, hB]

end Q473Plus.Effect.RankTables
