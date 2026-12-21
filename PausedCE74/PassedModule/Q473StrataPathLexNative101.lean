import Q473StrataLexCasesNative101
import Q473StrataPathMaxNative101
import Q473StrataLexRankNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem pathRankNative101 (r : ℕ → ℕ × ℕ) (n : ℕ)
    (h : ∀ i < n, Prod.Lex (· < ·) (· < ·) (r (i + 1)) (r i)) :
    ∃ m : ℕ, ∀ i < n,
      (r (i + 1)).1 * (m + 1) + (r (i + 1)).2 <
        (r i).1 * (m + 1) + (r i).2 := by
  obtain ⟨m, hm⟩ := pathBoundNative101 r n
  refine ⟨m, ?_⟩
  intro i hi
  exact lexRankNative100 (hm i hi) (lexCasesNative101 _ _ (h i hi))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
