import Q473Plus.Effect.RepresentedCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
variable {K : Type} [Field K] (P : Ranked K → Prop)

def mixedTestStep (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n)
    (finiteCheck : ℕ → Bool) : Candidate (Subtype P) → Bool
  | .terminal d => decide (a.val.r = 0) || decide (a.val.d = 0) || finiteCheck d
  | .projection n b f => testStep P a checks (.projection n b f)

theorem mixedTestStep_sound (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n)
    (finiteCheck : ℕ → Bool)
    (finiteSound : ∀ d, finiteCheck d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (s : Candidate (Subtype P)) (ok : mixedTestStep P a checks finiteCheck s = true) :
    geometricStep P a s := by
  cases s with
  | terminal d =>
    simp only [mixedTestStep, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with (hr | hd) | hf
    · exact Or.inl hr
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (finiteSound d hf))
  | projection n b f => exact testStep_sound P a checks (.projection n b f) ok

theorem mixedTestStep_terminal (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n)
    (finiteCheck : ℕ → Bool) (d : ℕ)
    (h : a.val.r = 0 ∨ a.val.d = 0 ∨ finiteCheck d = true) :
    mixedTestStep P a checks finiteCheck (.terminal d) = true := by
  simpa only [mixedTestStep, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
