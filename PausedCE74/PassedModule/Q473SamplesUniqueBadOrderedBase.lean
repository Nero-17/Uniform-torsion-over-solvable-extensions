import Q473SamplesFirstBadOrdered
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.uniqueBadOrderedBase {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (u : Fin n → Fin m) :
    let xs := List.ofFn (fun j => (u j).val)
    ∃! i : ℕ, i ≤ n ∧ (¬ a.family.powers.good s.V points (xs.take i).reverse) ∧
      (∀ j < i, a.family.powers.good s.V points (xs.take j).reverse) ∧
      (∀ j < i, let ys := (xs.take j).reverse;
        ∃ e : ∀ y ∈ ys, y < m,
          (a.family.powers.tuple points ys e).val ≫ a.family.powers.q ys.length = b ∧
          (a.family.powers.tuple points ys e).val (IsLocalRing.closedPoint K) ∈ s.V ys.length) ∧
      (¬ a.family.powers.good s.V points xs.reverse) := by
  let xs := List.ofFn (fun j => (u j).val)
  obtain ⟨i, hi, bad, beforeBad, _⟩ := s.firstBadOrderedCoordinate points hb avoid u
  refine ⟨i, ⟨hi, bad, beforeBad, ?_, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨e, hit⟩ := beforeBad j hj
    exact ⟨e, (a.family.powers.tuple points (xs.take j).reverse e).property, hit⟩
  · rintro ⟨e,hit⟩
    have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
        z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V j := by
      rintro _ rfl
      exact avoid
    exact top _ (by simp [xs] : xs.reverse.length = n)
      (a.family.powers.tuple points xs.reverse e).val
      (by rw [← Category.assoc, (a.family.powers.tuple points xs.reverse e).property, hb.1]) hit
  · rintro j ⟨_, badj, beforeJ, _, _⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => bad (beforeJ i lt)))
      (Nat.le_of_not_gt (fun lt => badj (beforeBad j lt)))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
