import Q473Plus.Effect.CubeTorsion
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open CornerTransport Q473.Polar Coleman Matrix

def colemanFamily (count : ℕ → ℕ → ℕ) (g d : ℕ) :=
  cornerCatalog (fourthRank (fun m _ => 4*m^2) g d) (fourthTables (metricTables count) g d)

def colemanDisc (count : ℕ → ℕ → ℕ) (g d : ℕ) :=
  (Finset.range ((colemanFamily count g d).sup Sigma.fst + 1)).sup fun k =>
    (tableSlice (colemanFamily count g d) k).sup fun c => (tableTrace c).det.natAbs

theorem coleman_catalog {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference) (j : ProductEntry g d) :
    ∃ k ≤ (colemanFamily count g d).sup Sigma.fst,
      ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ tableSlice (colemanFamily count g d) k ∧
        (tableTrace (regularCoefficients E)).det.natAbs ≤ colemanDisc count g d ∧
        ∀ n, ∀ f : productOrder j →+* Matrix (Fin n) (Fin n) ℤ,
          (Matrix.of fun i l => (f (basisElement E i) * f (basisElement E l)).trace).det.natAbs ≤
            catalogDisc ((colemanFamily count g d).sup Sigma.fst) n
              (tableSlice (colemanFamily count g d)) := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  have estimate : ∀ k s, EuclideanVolumeEstimate k s :=
    fun k s => volume_of_hadamard_minkowski gram_volume_le (minkowski_cube cube s _)
  have cover : ∃ k ≤ (colemanFamily count g d).sup Sigma.fst,
      ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ tableSlice (colemanFamily count g d) k := by
    have pos : ∀ a b, ∀ i : ProductEntry a b, 0 < i.variety.dim →
        ∃ (B : AbelianVariety i.K) (_ : B.dim = i.variety.dim)
          (P : BinaryProduct i.variety B) (W : FinitePower P.variety 4),
          ∃ k ≤ 4*W.variety.dim^2, ∃ D : Coordinates (1 : groundOrder W.variety) k,
            regularCoefficients D ∈ metricTables count W.variety.dim b k := by
      intro a b i hi
      obtain ⟨B,hB,P,W,data⟩ := positive a b i hi
      refine ⟨B,hB,P,W,?_⟩
      have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
      obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
      exact homology_tables comparison.integral hm L e hs count (d := b) hcard f inj adj tr res point polar
    obtain ⟨B,P,W,k,hk,F,mem,nz⟩ := all_metric_tables comparison ss count pos g d j
    exact ground_corner_tables j (fourthTables (metricTables count) g d) estimate W.variety
      ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz
  obtain ⟨k,hk,E,mem⟩ := cover
  refine ⟨k,hk,E,mem,?_,fun n f => table_disc_le E f hk mem⟩
  unfold colemanDisc
  exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    (Finset.le_sup_of_le mem le_rfl)
end Q473Plus.Effect.RankTables

