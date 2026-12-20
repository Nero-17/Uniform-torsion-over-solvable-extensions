import FiberStageAppend

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.allActualPrefixesAvoid {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k) :
    ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse := by
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  have down : ∀ d : ℕ, ∀ xs : List ℕ, xs.length + d = n →
      ¬ a.family.powers.good s.V points xs.reverse := by
    intro d
    induction d with
    | zero =>
      rintro xs len ⟨hx,hit⟩
      exact top _ (by simpa using len : xs.reverse.length = n)
        (a.family.powers.tuple points xs.reverse hx).val
        (by rw [← Category.assoc, (a.family.powers.tuple points xs.reverse hx).property, hb.1]) hit
    | succ d ih =>
      intro xs len good
      have hi : xs.length < n := by omega
      have occurrence := s.appendBadActual h points hb xs hi good
      have full : (Finset.range k).filter (fun x =>
          ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k := by
        apply Finset.filter_true_of_mem
        intro x _
        exact ih (xs ++ [x]) (by simp only [List.length_append, List.length_singleton]; omega)
      rw [full, Finset.card_range] at occurrence
      exact small ⟨xs.length, hi⟩ occurrence
  intro xs le
  exact down (n - xs.length) xs (by omega)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
