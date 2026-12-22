import Q473Plus.Effect.ProjectiveCut

namespace Q473Plus.Effect.Payload

theorem scaleWord {K S : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}
    (u : Sˣ) (H : Fin l → S) {d : ℕ} (C : (Fin d → Fin l) → K) :
    (∑ w, C w • ∏ i, (H (w i) * (u : S))) ≠ 0 →
    (∑ w, C w • ∏ i, H (w i)) ≠ 0 := by
  intro hn hz
  apply hn
  simp only [Finset.prod_mul_distrib, ← smul_mul_assoc, ← Finset.sum_mul, hz, zero_mul]

end Q473Plus.Effect.Payload

