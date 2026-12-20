import Q473Plus.Effect.HomologyTorsion
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
open Q473.Polar Coleman Module Matrix
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 3000000 in
theorem fixed_tables_of_marked {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ)
    (rankData : Module.Free ℤ ↥(groundOrder A) ∧ Module.Finite ℤ ↥(groundOrder A) ∧
      Module.finrank ℤ ↥(groundOrder A) ≤ (2*A.dim)^2)
    (data : markedHomology A (count A.dim d)) :
    ∃ k ≤ 4*A.dim^2, ∃ D : Coordinates (1 : groundOrder A) k,
      regularCoefficients D ∈ metricTables count A.dim d k := by
  obtain ⟨free,finite,bound⟩ := rankData
  obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,restriction,point,polar⟩ := data
  letI := NormedRing.induced R _ f inj
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  obtain ⟨inv,sq,degree⟩ := homology_metric f inj adj
  let T := homologyTrace f
  obtain ⟨v,hv⟩ := rational_isometric_embedding (realRosati T) (realRosati_symm T inv)
    (fun x => (sq x).symm)
  let u : ↥(groundOrder A) ≃ₗ[ℤ] L.toAddSubgroup := e.toAddEquiv.toIntLinearEquiv
  let : Module.Finite ℤ L.toAddSubgroup := Module.Finite.of_surjective u.toLinearMap u.surjective
  let : Module.Free ℤ L.toAddSubgroup := Module.Free.of_equiv u
  have unit : ‖(1:R)‖ = Real.sqrt (2*A.dim) := by
    have h := sq 1
    rw [star_one,one_mul,degree] at h
    rw [← h,Real.sqrt_sq (norm_nonneg _)]
  have nz : (1:R) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at unit
    exact (by positivity : 0 < Real.sqrt (2*(A.dim : ℝ))).ne unit
  have : Nontrivial L.toAddSubgroup := ⟨⟨⟨1,L.one_mem⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
  have cap : finrank ℤ L.toAddSubgroup ≤ 4*A.dim^2 := by
    rw [← u.finrank_eq,show 4*A.dim^2 = (2*A.dim)^2 by ring]
    exact bound
  obtain ⟨integer,pos,cs,_⟩ := rosati_data L hs T inv sq tr restriction
  have tab : ∃ D : Coordinates (1 : L) (Module.finrank ℤ L.toAddSubgroup),
      regularCoefficients D ∈ metricTables count A.dim d (Module.finrank ℤ L.toAddSubgroup) := by
    exact integral_table_cover L hs hm hcard Module.finrank_pos cap unit integer
      (fourEmbedding v) (four_norm v hv)
      (discrete_of_integer_energy _ integer _ (four_norm v hv)) point polar
      (rosatiForm L hs tr) pos cs
  obtain ⟨D,hD⟩ := tab
  refine ⟨_,cap,pullCoordinates e D,?_⟩
  rwa [pull_table]
end Q473Plus.Effect.RankTables
