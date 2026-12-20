import SearchProjection
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.firstBadOrderedCoordinate {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (u : Fin n → Fin m) :
    let xs := List.ofFn (fun j => (u j).val)
    ∃ i ≤ n, (¬ a.family.powers.good s.V points (xs.take i).reverse) ∧
      (∀ j < i, a.family.powers.good s.V points (xs.take j).reverse) ∧
      (i = 0 ∨ a.family.powers.good s.V points (xs.take (i - 1)).reverse) := by
  let xs := List.ofFn (fun j => (u j).val)
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  have bad : ∃ i : ℕ, ¬ a.family.powers.good s.V points (xs.take i).reverse := by
    refine ⟨n, ?_⟩
    rintro ⟨hx, hit⟩
    have len : (xs.take n).reverse.length = n := by simp [xs]
    exact top _ len (a.family.powers.tuple points (xs.take n).reverse hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs.take n).reverse hx).property, hb.1]) hit
  have first := Nat.find_spec bad
  have earlier : ∀ j < Nat.find bad, a.family.powers.good s.V points (xs.take j).reverse := by
    intro j hj
    exact Classical.byContradiction (Nat.find_min bad hj)
  have le : Nat.find bad ≤ n := by
    by_contra! hn
    obtain ⟨hx, hit⟩ := earlier n hn
    have len : (xs.take n).reverse.length = n := by simp [xs]
    exact top _ len (a.family.powers.tuple points (xs.take n).reverse hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs.take n).reverse hx).property, hb.1]) hit
  refine ⟨Nat.find bad, le, first, earlier, ?_⟩
  by_cases h : Nat.find bad = 0
  · exact Or.inl h
  · exact Or.inr (earlier _ (by omega))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
