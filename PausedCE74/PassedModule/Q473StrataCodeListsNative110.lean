import SearchExtend19Surj
namespace Q473Plus.Effect.FiniteProof.Extend19
open MvPolynomial
theorem codeListsNative110 {K ι : Type} [Field K]
    (c : ℕ → K) (hc : Function.Surjective c)
    (ps : List (MvPolynomial ι K)) :
    ∃ p : List (EquationCode ι), p.map (decodeEquation c) = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons f fs ih =>
    obtain ⟨s, hs⟩ := encodeEquation c hc f
    obtain ⟨p, hp⟩ := ih
    exact ⟨s :: p, by rw [List.map_cons, hs, hp]⟩

theorem codeTwoListsNative110 {K ι : Type} [Field K]
    (c : ℕ → K) (hc : Function.Surjective c)
    (ps qs : List (MvPolynomial ι K)) :
    ∃ p q : List (EquationCode ι),
      p.map (decodeEquation c) = ps ∧
      q.map (decodeEquation c) = qs := by
  obtain ⟨p, hp⟩ := codeListsNative110 c hc ps
  obtain ⟨q, hq⟩ := codeListsNative110 c hc qs
  exact ⟨p, q, hp, hq⟩
end Q473Plus.Effect.FiniteProof.Extend19
