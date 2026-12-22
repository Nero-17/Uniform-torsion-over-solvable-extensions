import Q473Plus.Effect.GreedyIndependent
import Q473Plus.Effect.GramVolume
import Q473Plus.Effect.CubeMinima
namespace Q473Plus.Effect.RankTables

theorem minkowski_cube (ref : CubeMinimaReference) (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    MinkowskiSecondCube r V := by
  intro j inj finite radii pos low
  exact cube_minima ref j (greedy_independent j inj finite) radii pos low

theorem volume_of_cube (ref : CubeMinimaReference) (k r : ℕ) :
    EuclideanVolumeEstimate k r :=
  volume_of_hadamard_minkowski gram_volume_le (minkowski_cube ref r _)

end Q473Plus.Effect.RankTables
