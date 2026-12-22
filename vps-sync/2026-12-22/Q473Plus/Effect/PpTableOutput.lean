import Q473Plus.Effect.DiscToTables
import Q473Plus.Effect.FullModelOutput
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem pp_table_output {g d rankCap : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4), pp W.variety)
    (catalog : ∀ k, Finset (ProductTable k))
    (bound : ∀ j : ProductEntry (16*g) d, pp j.variety →
      ∃ k ≤ rankCap, ∃ D : Coordinates (1 : groundOrder j.variety) k,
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
  apply full_model_output (g := g) (d := d) (rankCap := rankCap) analytic ss cube catalog
  intro j
  obtain ⟨B,hB,P,W,hpp⟩ := zarhin j
  have hdim : W.variety.dim ≤ 16*g := by
    rw [W.dim,P.dim,hB]
    have hj := j.dimension
    omega
  let t : ProductEntry (16*g) d := ⟨j.K,W.variety,hdim,j.degree⟩
  exact ⟨B,P,W,bound t hpp⟩

def traceMaximum (rankCap : ℕ) (catalog : ∀ k, Finset (ProductTable k)) :=
  (Finset.range (rankCap + 1)).sup fun k => (catalog k).sup fun c => (tableTrace c).det.natAbs

theorem le_traceMaximum_of_mem {rankCap k : ℕ} {catalog : ∀ k, Finset (ProductTable k)}
    {c : ProductTable k} (hk : k ≤ rankCap) (hc : c ∈ catalog k) :
    (tableTrace c).det.natAbs ≤ traceMaximum rankCap catalog :=
  Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    (Finset.le_sup_of_le hc le_rfl)


theorem cover_of_one_disc {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (cube : CubeMinimaReference) (rankCap : ℕ) (δ : ℕ)
    (rosati : RosatiAction ↥(groundOrder A) (2*A.dim)) :
    (∃ k ≤ rankCap, ∃ D : Coordinates (1 : groundOrder A) k,
       (tableTrace (regularCoefficients D)).det.natAbs ≤ δ) →
    ∃ k ≤ rankCap, ∃ D : Coordinates (1 : groundOrder A) k,
       regularCoefficients D ∈ discTables δ k := by
  rintro ⟨k,hk,D,hD⟩
  exact ⟨k,hk,disc_to_tables cube D hD rosati⟩

end Q473Plus.Effect.RankTables
