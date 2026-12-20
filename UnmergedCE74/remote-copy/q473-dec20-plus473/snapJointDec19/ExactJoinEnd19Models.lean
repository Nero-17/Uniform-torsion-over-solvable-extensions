import Q473Plus.Effect.FullModelOutput
import Q473Plus.Effect.RightLattices
import MetricIsogenyLink
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem full_metric_models_end19 {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (count : ℕ → ℕ → ℕ)
    (models : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        B.dim = j.variety.dim ∧ fixedTableCoverage W.variety count d) :
    let rankCap := fourthRank (fun m _ => 4*m^2) (2*g) d
    let catalog := fourthTables (metricTables count) (2*g) d
    (∀ j : ProductEntry g d, ∀ σ : j.K →+* ℂ,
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
          ∀ i x, B (ρ (basisElement D i) *ᵥ x) = Y i *ᵥ B x) ∧
    (∀ {K : Type} [Field K] [NumberField K], MilneKInverse K → Module.finrank ℚ K ≤ d →
       ∀ {A B : AbelianVariety K}, BinaryProduct A B → A.dim ≤ g → B.dim ≤ g →
       ∀ f : GroundMap A B, Function.Surjective f.pts → ∀ [Finite f.pts.ker],
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog)) := by
  intro rankCap catalog
  apply full_model_output (rankCap := rankCap) (g := g) (d := d) analytic ss cube catalog
  intro j
  obtain ⟨B,P,W,hB,k,hk,D,mem⟩ := models j
  obtain ⟨le,hit,_⟩ := fourth_tables
    (analytic_from_geometric_uniformisation analytic).1 ss (fun m _ => 4*m^2)
    (metricTables count) hB P W (b := d) j.dimension D hk mem
  exact ⟨B,P,W,k,le,D,hit⟩

#print axioms full_metric_models_end19
#print axioms effective_left_lattices
#print axioms effective_right_lattices
end Q473Plus.Effect.RankTables