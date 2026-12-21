import Q473StrataLexCasesNative101
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem flatEdgeNative101 {p c : ℕ × ℕ} (he : p = c) :
    ¬ Prod.Lex (· < ·) (· < ·) c p := by
  subst c
  intro h
  simpa using lexCasesNative101 p p h
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
