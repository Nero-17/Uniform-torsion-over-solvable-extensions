import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.actualRepeatedReindexAvoid {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k) :
    (∀ (i : ℕ), i ≤ n → ∀ x : Fin k,
      ¬ a.family.powers.good s.V points (List.replicate i x.val)) ∧
    (∀ (r i : ℕ), i ≤ n → ∀ (u : Fin r → Fin k) (f : Fin i → Fin r),
      ¬ a.family.powers.good s.V points
        (List.ofFn (fun j => (u (f j)).val)).reverse) ∧
    (∀ (r i : ℕ), i ≤ n → ∀ (u : Fin r → ↥(Finset.range k)) (f : Fin i → Fin r),
      ¬ a.family.powers.good s.V points
        (List.ofFn (fun j => (u (f j)).val)).reverse) := by
  have all := s.allActualPrefixesAvoid h points hb avoid small
  have reindex : ∀ (r i : ℕ), i ≤ n → ∀ (u : Fin r → Fin k) (f : Fin i → Fin r),
      ¬ a.family.powers.good s.V points
        (List.ofFn (fun j => (u (f j)).val)).reverse := by
    intro r i hi u f
    exact all _ (by simpa only [List.length_ofFn] using hi)
  refine ⟨?_, reindex, ?_⟩
  · intro i hi x
    have hr := all (List.replicate i x.val).reverse (by simpa using hi)
    simpa only [List.reverse_reverse] using hr
  · intro r i hi u f
    exact reindex r i hi (fun j => ⟨(u j).val, Finset.mem_range.mp (u j).property⟩) f

#print axioms Stage.actualRepeatedReindexAvoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
