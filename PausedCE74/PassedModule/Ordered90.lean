import SamplesJointPool66

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Fin n → ℕ)
    (cap : ∀ i m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ cost i)

include hb avoid cap in
theorem Stage.orderedDescend90 (large : ∀ i, cost i < k)
    (pref : List ℕ) (le : pref.length ≤ n) :
    ¬ a.family.powers.good s.V points pref.reverse := by
  have descend : ∀ fuel : ℕ, ∀ xs : List ℕ, xs.length + fuel = n →
      ¬ a.family.powers.good s.V points xs.reverse := by
    intro fuel
    induction fuel with
    | zero =>
      intro xs len good
      have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
          z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V j := by
        intro j hj
        subst j
        exact avoid
      obtain ⟨hx, hit⟩ := good
      exact top _ (by simpa using len : xs.reverse.length = n)
        (a.family.powers.tuple points xs.reverse hx).val
        (by rw [← Category.assoc, (a.family.powers.tuple points xs.reverse hx).property, hb.1]) hit
    | succ fuel ih =>
      intro xs len good
      have lt : xs.length < n := by omega
      have stop (x : ℕ) : ¬ a.family.powers.good s.V points (xs ++ [x]).reverse :=
        ih (xs ++ [x]) (by simp only [List.length_append, List.length_singleton]; omega)
      have full : ((Finset.range k).filter (fun x =>
          ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)) = Finset.range k := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨And.left, fun hx => ⟨hx, stop x⟩⟩
      have hit := s.appendBadActual h points hb xs lt good
      have bound := cap ⟨xs.length,lt⟩ _ hit
      rw [full, Finset.card_range] at bound
      exact Nat.not_le_of_lt (large _) bound
  exact descend (n - pref.length) pref (by omega)

include hb avoid cap in
theorem Stage.orderedPrefixes90 {l : ℕ} (u : Fin l → Fin k)
    (t : ℕ) (ht : t ≤ l) (tn : t ≤ n)
    (good : a.family.powers.good s.V points
      ((List.ofFn (fun j => (u j).val)).take t).reverse) :
    ∃ i : Fin n, k ≤ cost i := by
  by_contra missing
  have large (i : Fin n) : cost i < k :=
    lt_of_not_ge (fun ge => missing ⟨i,ge⟩)
  exact s.orderedDescend90 h points hb avoid cost cap large
    ((List.ofFn (fun j => (u j).val)).take t)
    (by simpa [List.length_take, min_eq_left ht] using tn) good

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

