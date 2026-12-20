import Q473Plus.Effect.BuildTower
import Mathlib.AlgebraicGeometry.Morphisms.Separated

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000

theorem hilbertSeparated {K : Type} [Field K] (F : GeometricFamily K)
    [IsSeparated F.π] [F.B.IsSeparated] (n : ℕ) :
    (F.powers.W n).IsSeparated := by
  induction n with
  | zero =>
    change F.B.IsSeparated
    infer_instance
  | succ n ih =>
    letI : IsSeparated (F.powers.p n) := by
      change IsSeparated (pullback.fst (F.stage n).2 F.π)
      infer_instance
    apply (Scheme.isSeparated_iff _).mpr
    rw [← terminal.comp_from (F.powers.p n)]
    infer_instance

#print axioms hilbertSeparated
end Q473Plus.Effect.FiniteProof.Project19
