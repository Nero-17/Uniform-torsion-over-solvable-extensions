import SamplesOrderedImageCount1010

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
theorem Stage.repeatedCoordinateRestriction90 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k)
    {α : Type*} (f : α → Fin k) :

    ∀ i ≤ n,
      Nat.card ↥(Set.range (fun u : Fin i → α => fun j => points (f (u j)))) =
        Nat.card ↥(Set.range f) ^ i ∧
      ∀ (l : ℕ) (u : Fin l → α) (q : Fin i → Fin l),
        ¬ a.family.powers.good s.V points
          ((List.ofFn (fun j => u (q j))).map (fun x => (f x).val)).reverse := by
  intro i hi
  obtain ⟨count, excluded⟩ := s.orderedImageCount1010 h points hb avoid small f i hi
  exact ⟨count, fun _ u q => excluded (fun j => u (q j))⟩

theorem samePoolPower90 {A B X : Type*} {k : ℕ} (points : Fin k ↪ X)
    (f : A → Fin k) (g : B → Fin k) (same : Set.range f = Set.range g)
    (i : ℕ) :
    Nat.card ↥(Set.range (fun u : Fin i → B => fun j => points (g (u j)))) =
      Nat.card ↥(Set.range f) ^ i := by
  rw [distinctOrderedPointOutputs points g i, same]

#print axioms Stage.repeatedCoordinateRestriction90
#print axioms samePoolPower90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
