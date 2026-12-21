import TowerEnd24Cube
import ClassesCorner
import TowerEnd24Marked
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem audit08_marked_models {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : coordinateCubeMinima24) (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ j : ProductEntry (2*g) d, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), pp W.variety)
    (marked : ∀ t : ProductEntry (8*(2*g)) d, 0 < t.variety.dim →
      pp t.variety → markedHomology t.variety (count t.variety.dim d)) :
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
          ∀ (v : Fin k → ℤ) x, B (ρ (∑ i, v i • basisElement D i) *ᵥ x) = (∑ i, v i • Y i) *ᵥ B x) ∧
    (∀ {K : Type} [Field K] [NumberField K], MilneKInverse K → Module.finrank ℚ K ≤ d →
       ∀ {A B : AbelianVariety K}, BinaryProduct A B → A.dim ≤ g → B.dim ≤ g →
       ∀ f : GroundMap A B, Function.Surjective f.pts → ∀ [Finite f.pts.ker],
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog ∧
      ∀ p : ℕ, candidateBound rankCap g catalog < p → ¬ p ∣ Nat.card t.pts.ker) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog)) := by
  intro rankCap catalog
  have cover : ∀ t : ProductEntry (8*(2*g)) d, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety count d := by
    intro t ht hpp
    exact fixed_tables_of_marked t.variety ht count d
      (ground_free_rank (analytic_from_geometric_uniformisation analytic).1.integral t.variety)
      (marked t ht hpp)
  obtain ⟨hom,iso⟩ := classes_corner_catalog (g := g) (d := d) analytic ss
    (towerEnd24_cube_reference cube) count pp zarhin cover
  constructor
  · intro j σ
    obtain ⟨ι,e,ρ,hι,he,hρ,hact,k,D,Y,hit,B,hB⟩ := hom j σ
    refine ⟨ι,e,ρ,hι,he,hρ,hact,k,D,Y,hit,B,?_⟩
    intro v x
    rw [map_sum, Matrix.sum_mulVec, map_sum, Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, Matrix.smul_mulVec, map_zsmul, Matrix.smul_mulVec, hB]
  · intro K field nf milne hd A B P ha hb f hf fin
    obtain ⟨⟨t,surj,ft,le⟩,rev⟩ := iso milne hd P ha hb f hf
    letI : Finite t.pts.ker := ft
    refine ⟨⟨t,surj,ft,le,?_⟩,rev⟩
    intro p hp dvd
    exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos dvd).trans le)) hp

end Q473Plus.Effect.RankTables
