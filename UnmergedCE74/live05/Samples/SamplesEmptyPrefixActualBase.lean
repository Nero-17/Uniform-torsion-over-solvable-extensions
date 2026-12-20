import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.emptyPrefix_actualBase (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    {k : ℕ} (points : Fin k ↪ a.family.points b)
    (bad : ¬ a.family.powers.good s.V points []) :
    (a.family.powers.basePart s.V).valid b ∧
      (s.actualLabels h (some none)).family.occurs k := by
  have valid : (a.family.powers.basePart s.V).valid b := by
    refine ⟨hb.1, hb.2, ?_⟩
    intro hit
    exact bad ⟨by simp, by rw [Q473Plus.Effect.Payload.GeometricFamily.Tower.tuple]; exact hit⟩
  refine ⟨valid, ?_⟩
  letI := h.irrBase
  exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
    (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 k
    ⟨b, valid, ⟨points⟩⟩

#print axioms Stage.emptyPrefix_actualBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
