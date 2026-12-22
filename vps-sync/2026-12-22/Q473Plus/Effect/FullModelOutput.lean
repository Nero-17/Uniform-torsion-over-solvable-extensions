import Q473Plus.Effect.EmbeddingPairs
import Q473Plus.Effect.BothIsogenies
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem full_model_output {g d rankCap : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (catalog : ∀ k, Finset (ProductTable k))
    (ambient : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (k : ℕ), k ≤ rankCap ∧ ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ catalog k) :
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
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  constructor
  · intro j σ
    apply embedding_pairs analytic ss cube _ _ j σ
    intro i
    let i' : ProductEntry (2*g) d := ⟨i.K,i.variety,i.dimension.trans (by omega),i.degree⟩
    obtain ⟨T,U,W,k,hk,D,mem⟩ := ambient i'
    exact ground_corner_tables i catalog (volume_of_cube cube) W.variety
      ((GroundFactor.left U).trans (GroundFactor.first W)) D hk mem
      (ground_table_regular comparison ss W.variety D)
  intro K _ _ milne hd A B P ha hb f hf _
  have hP : P.variety.dim ≤ 2*g := by rw [P.dim]; omega
  let j : ProductEntry (2*g) d := ⟨K,P.variety,hP,hd⟩
  obtain ⟨T,U,W,k,hk,D,mem⟩ := ambient j
  have nd := ground_table_regular comparison ss W.variety D
  let common := (GroundFactor.left U).trans (GroundFactor.first W)
  let l := (GroundFactor.left P).trans common
  let r := (GroundFactor.right P).trans common
  constructor
  · exact GroundFactor.bounded analytic milne D hk catalog mem nd (volume_of_cube cube k) ha f hf l r
  obtain ⟨v,hv,hw⟩ := k_inverse_both K milne f hf
  obtain ⟨ι,u,_⟩ := (comparison K).1 W.variety
  obtain ⟨z,hz,onto,fin,hcard⟩ := candidate_degree r.idem l.idem D _ hk
    catalog mem nd (volume_of_cube cube k)
    (r.embed l v) (l.embed r f) (Nat.card f.pts.ker) Nat.card_pos
    (r.corner l v) (r.inverse l v f _ hw) (l.corner r f) (l.inverse r f v _ hv)
    hb (r.projected analytic) (W.variety.divisible_of_uniformisation ι u)
  obtain ⟨t,ht,hfin,hsize⟩ := r.extract l z hz onto fin
  exact ⟨t,ht,hfin,hsize.trans hcard⟩
end Q473Plus.Effect.RankTables
