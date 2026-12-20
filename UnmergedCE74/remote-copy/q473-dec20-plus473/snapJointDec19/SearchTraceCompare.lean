import SearchAcceptedCut
import Q473Plus.Effect.FieldDiscriminant

namespace Q473Plus.Effect.FiniteProof

theorem discCodeBound_eq {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℤ) :
    discCodeBound M = traceDiscriminant M := by
  let G := Matrix.of fun i j => (M i * M j).trace
  have h : discCode M = (G.det : ℚ) := by
    change discCode M = (Int.castRingHom ℚ) G.det
    rw [RingHom.map_det]
    unfold discCode
    apply congrArg Matrix.det
    ext i j
    simp [G, Matrix.trace, Matrix.mul_apply]
  have hz : (G.det.natAbs : ℚ) = |(G.det : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [discCodeBound, h, ← hz, Nat.ceil_natCast]
  <;> rfl

#print axioms discCodeBound_eq
end Q473Plus.Effect.FiniteProof
