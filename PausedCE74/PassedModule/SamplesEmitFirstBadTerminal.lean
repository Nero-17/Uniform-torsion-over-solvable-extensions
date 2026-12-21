import SamplesEmitPoints
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.emit_first_bad_terminal {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (priorGood : ∀ j ≤ xs.length, a.family.powers.good s.V points (xs.take j).reverse)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ m, occ x m → sampleCheck occ m u)
    (tag : α)
    (root : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m →
      occ tag m)
    (u : Instruction α) (t : ℕ) (yes : verify tag u t = true)
    (below : ∀ y ∈ (plans u).flatMap support,
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    let bad := (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)
    let B := (FiniteProof.bound (readPlans (parseCode verify)) tag
      (emit_code verify tag u t yes below)).val
    (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs bad.card ∧
    bad.card ≤ B ∧
    (xs.length + 1 = n → bad = Finset.range k ∧
      (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs k ∧ k ≤ B) := by
  intro bad B
  have good : a.family.powers.good s.V points xs.reverse := by
    simpa using priorGood xs.length le_rfl
  have actual : (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs bad.card :=
    s.appendBadActual h points hb xs hi good
  have small : bad.card ≤ B :=
    s.emit_points_bad_bound h points hb xs hi good verify occ safe tag root u t yes below
  refine ⟨actual, small, ?_⟩
  intro last
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  have full : bad = Finset.range k := by
    apply Finset.filter_true_of_mem
    intro x _
    rintro ⟨hx, hit⟩
    exact top _ (by simpa using last : (xs ++ [x]).reverse.length = n)
      (a.family.powers.tuple points (xs ++ [x]).reverse hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs ++ [x]).reverse hx).property, hb.1]) hit
  rw [full, Finset.card_range] at actual small
  exact ⟨full, actual, small⟩

#print axioms Stage.emit_first_bad_terminal
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

