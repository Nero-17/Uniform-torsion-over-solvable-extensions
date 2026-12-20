import FiberActualExtensionCount

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.actualExtensionWitness {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (good : a.family.powers.good s.V points xs.reverse)
    (M : ℕ) (bound : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m → m ≤ M)
    (large : M < k) :
    ∃ x : Fin k, a.family.powers.good s.V points (xs ++ [x.val]).reverse := by
  have lower := (s.actualExtensionCount h points hb xs hi good M bound).2
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt large) lower)
  obtain ⟨mem, hit⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x, Finset.mem_range.mp mem⟩, hit⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
