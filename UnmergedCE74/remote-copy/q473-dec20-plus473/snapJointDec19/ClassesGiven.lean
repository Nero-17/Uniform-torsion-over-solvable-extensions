import ExactJoinEnd19Column
import ExactJoinEnd19Models
import MonoModelTwoEntry
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem classes_given_catalog {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (rankCap : ℕ) (given : ∀ k, Finset (ProductTable k))
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ j : ProductEntry (2*g) d, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), pp W.variety)
    (cover : ∀ t : ProductEntry (16*g) d, 0 < t.variety.dim → pp t.variety →
      ∃ k ≤ rankCap, ∃ D : Coordinates (1 : groundOrder t.variety) k,
        regularCoefficients D ∈ given k) :
    let catalog := fun k => given k ∪ metricTables (fun _ _ => 0) 0 d k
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
  intro catalog
  apply full_model_output (rankCap := rankCap) (g := g) (d := d) analytic ss cube catalog
  intro j
  by_cases h : 0 < j.variety.dim
  · obtain ⟨B,hB,P,W,hpp⟩ := zarhin j h
    have hd : W.variety.dim = 8*j.variety.dim := by rw [W.dim,P.dim,hB]; omega
    have hj := j.dimension
    let t : ProductEntry (16*g) d := ⟨j.K,W.variety,by omega,j.degree⟩
    obtain ⟨k,hk,D,mem⟩ := cover t (show 0 < W.variety.dim by omega) hpp
    exact ⟨B,P,W,k,hk,D,Finset.mem_union.mpr (Or.inl mem)⟩
  · have hz := Nat.eq_zero_of_not_pos h
    let comparison := (analytic_from_geometric_uniformisation analytic).1
    let geom := products_of_comparison comparison.integral
    obtain ⟨P⟩ := geom.prod j.variety j.variety
    obtain ⟨W⟩ := geom.power P.variety 4 (by decide)
    have hw : W.variety.dim = 0 := by rw [W.dim,P.dim,hz]
    obtain ⟨D,mem⟩ := zero_table comparison.integral W.variety hw
      (Coleman.shortCap 0 0^2) (Coleman.shortCap 0 0^3)
    exact ⟨j.variety,P,W,0,Nat.zero_le _,D,Finset.mem_union.mpr (Or.inr mem)⟩

#print axioms classes_given_catalog
end Q473Plus.Effect.RankTables
