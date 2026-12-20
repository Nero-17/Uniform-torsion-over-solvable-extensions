import SamplesRankPointsInduction

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.prefixStop {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (xs : List ℕ) (hlen : xs.length ≤ n)
    (good : a.family.powers.good s.V points xs.reverse) :
    ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
      a.family.powers.good s.V points ys.reverse ∧
      (∀ x < k, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
      (s.actualLabels h (some (some ⟨ys.length, hi⟩))).family.occurs k := by
  have hi : xs.length < n := by
    apply lt_of_le_of_ne hlen
    intro eq
    have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
        z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V j := by
      intro j hj
      subst j
      exact avoid
    obtain ⟨hx, hit⟩ := good
    exact top _ (by simpa using eq : xs.reverse.length = n)
      (a.family.powers.tuple points xs.reverse hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points xs.reverse hx).property, hb.1]) hit
  by_cases step : ∃ x < k, a.family.powers.good s.V points (xs ++ [x]).reverse
  · obtain ⟨x, _, nextGood⟩ := step
    obtain ⟨ys, hy, ⟨tail, he⟩, gy, stop, actual⟩ :=
      Stage.prefixStop s h points hb avoid (xs ++ [x]) (by simpa using hi) nextGood
    exact ⟨ys, hy, ⟨x :: tail, by simpa using he⟩, gy, stop, actual⟩
  · push_neg at step
    refine ⟨xs, hi, ⟨[], by simp⟩, good, step, ?_⟩
    have actual := s.appendBadActual h points hb xs hi good
    have full : (Finset.range k).filter (fun x =>
        ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k := by
      apply Finset.filter_true_of_mem
      intro x hx
      exact step x (Finset.mem_range.mp hx)
    rw [full, Finset.card_range] at actual
    exact actual
termination_by n - xs.length
decreasing_by simp only [List.length_append, List.length_singleton] <;> omega

#print axioms Stage.prefixStop
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
