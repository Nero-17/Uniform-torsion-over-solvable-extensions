import Q473Plus.Effect.BuildTower
import Mathlib.AlgebraicGeometry.Geometrically.Integral
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] (F : GeometricFamily K) [Smooth F.π]
theorem powerSmoothToBase (n : ℕ) : Smooth (F.powers.q n) := by
  induction n with
  | zero => change Smooth (𝟙 F.B); infer_instance
  | succ n ih =>
    rw [← F.powers.comp]
    infer_instance

theorem powerLocallyFinite [LocallyOfFiniteType F.t] (n : ℕ) :
    LocallyOfFiniteType (F.powers.q n ≫ F.t) := by
  have := powerSmoothToBase F n
  infer_instance

theorem powerIntegral [GeometricallyIntegral F.π] [IsIntegral F.B]
    [IsLocallyNoetherian F.B] (n : ℕ) : IsIntegral (F.powers.W n) := by
  induction n with
  | zero => change IsIntegral F.B; infer_instance
  | succ n ih =>
    have sm := powerSmoothToBase F n
    have noeth : IsLocallyNoetherian (F.powers.W n) :=
      LocallyOfFiniteType.isLocallyNoetherian (F.powers.q n)
    change IsIntegral (pullback (F.powers.q n) F.π)
    infer_instance
#print axioms powerLocallyFinite
#print axioms powerIntegral
end Q473Plus.Effect.Payload.GeometricFamily
