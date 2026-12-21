import Q473StrataDropCountNative101
import Q473StrataPathLexNative101
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem lexRankDropCountNative102
    (r : ℕ → ℕ × ℕ) (c : ℕ → ℕ) (n m : ℕ)
    (hzero : c 0 = 0)
    (hb : ∀ i, i < n → (r (i + 1)).2 ≤ m)
    (step : ∀ i, i < n →
      (Prod.Lex (· < ·) (· < ·) (r (i + 1)) (r i) ∧ c (i + 1) = c i + 1) ∨
      (r (i + 1) = r i ∧ c (i + 1) = c i)) :
    c n ≤ (r 0).1 * (m + 1) + (r 0).2 ∧ c n ≤ n := by
  let rank : ℕ → ℕ := fun i => (r i).1 * (m + 1) + (r i).2
  apply rankDropCountNative101 rank c n hzero
  intro i hi
  rcases step i hi with ⟨hd, hc⟩ | ⟨he, hc⟩
  · exact .inl ⟨lexRankNative100 (hb i hi) (lexCasesNative101 _ _ hd),hc⟩
  · exact .inr ⟨by simp only [rank, he], hc⟩
#print axioms lexRankDropCountNative102
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
