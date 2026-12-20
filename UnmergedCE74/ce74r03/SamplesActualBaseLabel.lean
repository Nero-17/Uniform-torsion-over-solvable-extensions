import Q473SamplesBaseBound

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.actualBaseLabel_bound (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ b : Ranked K, Prod.Lex (· < ·) (· < ·) b.rank a.rank →
      b.family.FibreAt ℂ → ∃ B : ℕ, ∀ k, b.family.occurs k → k ≤ B) :
    ∃ B : ℕ, (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) ∧
      ∀ k, (a.family.powers.basePart s.V).occurs k → k ≤ B := by
  obtain ⟨B, hb⟩ := ih (s.actualLabels h (some none))
    (s.realizedBranch h none).property (s.branchComplex h good none)
  exact ⟨B, hb, s.samplesBaseBound h B hb⟩

#print axioms Stage.actualBaseLabel_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
