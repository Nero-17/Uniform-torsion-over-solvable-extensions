import Q473SamplesUniqueBadOrderedBase
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.orderedRightFirstFailure {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (u : Fin n → Fin m) (r : ℕ) (hr : r ≤ n)
    (start : ∀ j ≤ r, a.family.powers.good s.V points
      ((List.ofFn (fun l => (u l).val)).take j).reverse) :
    let xs := List.ofFn (fun j => (u j).val)
    ∃ j : Fin n, r ≤ j.val ∧
      (∀ l ≤ j.val, a.family.powers.good s.V points (xs.take l).reverse) ∧
      (xs.take j.val).take r = xs.take r ∧
      xs.take (j.val + 1) = xs.take j.val ++ [(u j).val] ∧
      (¬ a.family.powers.good s.V points ((u j).val :: (xs.take j.val).reverse)) ∧
      (∃ e : ∀ y ∈ (xs.take j.val).reverse, y < m,
        (a.family.powers.tuple points (xs.take j.val).reverse e).val ≫
          a.family.powers.q (xs.take j.val).reverse.length = b) := by
  let xs := List.ofFn (fun j => (u j).val)
  obtain ⟨i, ⟨le, bad, earlier, base, _⟩, _⟩ := s.uniqueBadOrderedBase points hb avoid u
  have lt : r < i := by
    by_contra! hi
    exact bad (start i hi)
  cases i with
  | zero => omega
  | succ j =>
    have hj : j < n := by omega
    have hstart : r ≤ j := by omega
    have hlen : j < xs.length := by simpa [xs] using hj
    have append : xs.take (j + 1) = xs.take j ++ [(u ⟨j,hj⟩).val] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [xs]
    obtain ⟨e, proj, _⟩ := base j (Nat.lt_succ_self j)
    refine ⟨⟨j,hj⟩, hstart, fun l hl => earlier l (Nat.lt_succ_of_le hl), ?_, append, ?_, e, proj⟩
    · simp only [List.take_take, Nat.min_eq_left hstart]
    · change ¬ a.family.powers.good s.V points (xs.take (j + 1)).reverse at bad
      rw [append] at bad
      simpa [List.reverse_append] using bad

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
