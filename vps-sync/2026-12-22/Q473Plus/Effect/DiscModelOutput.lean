import Q473Plus.Effect.DiscToTables
import Q473Plus.Effect.FullModelOutput
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem disc_model_output {g d δ : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), pp W.variety)
    (rosati : ∀ j : ProductEntry (16*g) d, pp j.variety →
      RosatiAction ↥(groundOrder j.variety) (2*j.variety.dim))
    (bound : ∀ j : ProductEntry (16*g) d, pp j.variety →
      ∀ k, ∀ D : Coordinates (1 : groundOrder j.variety) k,
        (tableTrace (regularCoefficients D)).det.natAbs ≤ δ) :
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
          homologyPairs ((cornerCatalog (4*(16*g)^2) (discTables δ)).sup Sigma.fst) g
            (tableSlice (cornerCatalog (4*(16*g)^2) (discTables δ))) ∧
        ∃ B : (Fin (2*j.variety.dim) → ℤ) ≃+ (Fin (2*j.variety.dim) → ℤ),
          ∀ i x, B (ρ (basisElement D i) *ᵥ x) = Y i *ᵥ B x) ∧
    (∀ {K : Type} [Field K] [NumberField K], MilneKInverse K → Module.finrank ℚ K ≤ d →
       ∀ {A B : AbelianVariety K}, BinaryProduct A B → A.dim ≤ g → B.dim ≤ g →
       ∀ f : GroundMap A B, Function.Surjective f.pts → ∀ [Finite f.pts.ker],
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (4*(16*g)^2) g (discTables δ)) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (4*(16*g)^2) g (discTables δ))) := by
  apply full_model_output (g := g) (d := d) (rankCap := 4*(16*g)^2) analytic ss cube (discTables δ)
  intro j
  obtain ⟨B,hB,P,W,hpp⟩ := zarhin j
  have hdim : W.variety.dim ≤ 16*g := by
    rw [W.dim,P.dim,hB]
    have hj := j.dimension
    omega
  let t : ProductEntry (16*g) d := ⟨j.K,W.variety,hdim,j.degree⟩
  obtain ⟨k,hk,C,hC⟩ := disc_ground_tables (δ := δ)
    (analytic_from_geometric_uniformisation analytic).1.integral cube W.variety
    (bound t hpp) (rosati t hpp)
  exact ⟨B,P,W,k,hk.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hdim 2)),C,hC⟩
end Q473Plus.Effect.RankTables
