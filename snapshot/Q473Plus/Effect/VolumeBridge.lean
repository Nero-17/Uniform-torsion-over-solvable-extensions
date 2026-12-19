import Q473Plus.Effect.GreedyMinimaVolume
import Q473Plus.Effect.GramHadamard

namespace Q473Plus.Effect.RankTables

theorem volume_of_hadamard_minkowski {k r : ℕ}
    (had : ∀ w : Fin r → MetricSpaceOf k (EuclideanSpace ℝ (Fin r)),
      Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖)
    (mink : MinkowskiSecondCube r (MetricSpaceOf k (EuclideanSpace ℝ (Fin r)))) :
    EuclideanVolumeEstimate k r := by
  intro j inj finite v h
  obtain ⟨hp,hm⟩ := greedy_volume mink j inj finite v h
  exact ⟨_,hp,gram_hadamard had j,hm⟩

end Q473Plus.Effect.RankTables
