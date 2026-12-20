import IRigidExact

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem points_mul_surjective473 (analytic : GeometricUniformisation)
    {p : ℕ} (hp : 0 < p) :
    Function.Surjective (fun x : A.Points => p • x) := by
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  exact A.divisible_of_uniformisation ι u p hp

theorem points_level_surjective473 (analytic : GeometricUniformisation)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Function.Surjective (levelProjection (M := A.Points) ℤ p n) :=
  levelProjection_surjective ℤ (points_mul_surjective473 A analytic hp) n

end Q473Plus.Effect.RankTables
